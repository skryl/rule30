import Rule30.CopperGuardPierWindow

/-!
A shift of the initial finite patch changes neither exterior.
There are no subsequent changes to the configuration.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

def translate (e : Encoding) (f : Word → Int) : Encoding where
  left := e.left
  right := e.right
  start v := e.start v-f v
  data := e.data

theorem translation (e : Encoding) (f : Word → Int) (v : Word) :
    (translate e f).row v=slide (e.row v) (f v) := by
  funext i
  simp only [Encoding.row,translate,slide,show (i<e.start v-f v)=(i+f v<e.start v) by
    apply propext;omega,
    show i-(e.start v-f v)=i+f v-e.start v by omega,
    show e.start v-f v-i=e.start v-(i+f v) by omega]

def drift (p : Program) (w : Word) (i : Int) := i-↑(distance p (age 0 w))
def code (p : Program) (f : Word → Word) (g : Word → Int) :=
  translate (encode fun v => board p (f v) 0) fun v => drift p (f v) (g v)

variable (p : Program) (w : Word) (i : Int)

theorem shifted :
    load p (age 0 w) i=slide (origin p w 0) (drift p w i) := by
  funext k
  have e := window p (age 0 w) 0 0 (k+drift p w i)
  rw [run,Nat.add_zero,show distance p 0=0 from Nat.mul_zero _,Int.natCast_zero,Int.sub_zero,
    drift,show k+(i-↑(distance p (age 0 w)))+↑(distance p (age 0 w))=k+i by omega] at e
  rw [load,slide,slide,drift,←e]
  rfl

theorem encoded (f : Word → Word) (g : Word → Int) (v : Word) :
    (code p f g).row v=load p (age 0 (f v)) (g v) := by
  rw [code,translation,GuardChime.encoded,shifted]
  rfl

def place (t : Nat) (k : Int) := k+↑t-drift p w i
def imageAt (j : Nat) : Row := fun k =>
  run (load p (age 0 w) i) (tick p w j) (place p w i (tick p w j) k)

theorem observed (j : Nat) : imageAt p w i j=rowAt p w 0 j := by
  funext k
  rw [imageAt,shifted,slideRun,slide,place,Int.sub_add_cancel,physical,
      show distance p 0=0 from Nat.mul_zero _,Int.natCast_zero,Int.add_zero]

theorem parses {j : Nat} (h : live p w j) (k : Nat) (v : Word) :
    parse (current p w) (raw p).length (imageAt p w i j) k v=true ↔
      j=k ∧ v=(state p w j).tape := by
  rw [observed]
  exact unique _ _ _ h _ _

theorem advance {j : Nat} (h : live p w (j+1)) :
    ∃d,0<d ∧ (∀n,Move (current p w) (Queue.Fast.shape p) (imageAt p w i j) n ↔ n=d) ∧
      tick p w (j+1)=tick p w j+scale p*d := by
  rw [observed]
  exact command _ _ _ h

end Rule30.Copper.GuardPier
