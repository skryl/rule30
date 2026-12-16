import Rule30.CopperGuardLockLatch

/-!
Align the station clock by taking zero or one extra startup tick.
A single period-143 western medium and a blank eastern medium
realize every such input as a finite patch.
-/
namespace Rule30.Copper.GuardLock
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
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

open Queue.Flare (edge edge_read)
variable (p : Program)

def west (t : Nat) := (-247:Int)-39*↑t
def east (t : Nat) : Int := ↑(endAt p)+↑t
def sample (t : Nat) :=
  List.ofFn fun k : Fin (east p t+1-west t).toNat => run (stock p) t (west t+↑k.val)
def plate (f : Word → Nat) : Encoding where
  left := edge
  right := Watched.code.right
  start w := west (f w)
  data w := sample p (f w)

theorem left (t : Nat) (i : Int) (h : i<west t) :
    run (stock p) t i=edge.read (west t-i-1).toNat := by
  obtain ⟨g,b⟩ := clean p
  rw [edge_read,(g.protected b _).1 i (by unfold Queue.Flare.gate west at *;omega)]
  exact same (by unfold Queue.Flare.gate west at *;omega)

theorem right (t : Nat) (i : Int) (h : east p t<i) : run (stock p) t i=false := by
  have e := (Pulse.dark (GuardPier.blank p) t).2 (i-↑t) (by unfold east at *;omega)
  rwa [frame,Int.sub_add_cancel] at e

theorem plateRow (f : Word → Nat) (w : Word) :
    (plate p f).row w=run (stock p) (f w) := by
  funext i
  rw [Encoding.row]
  dsimp only [plate]
  split
  · exact (left _ _ _ (by assumption)).symm
  split
  · simp only [sample,List.get_eq_getElem,List.getElem_ofFn,
      show west (f w)+↑(i-west (f w)).toNat=i by omega]
  rename_i h
  simp only [sample,List.length_ofFn] at h
  rw [right _ _ _ (by omega)]
  simp [Watched.code,Period.read]

def startup (j : Nat) := time p (rank j)%2
def layout (w : Word) (j : Nat) := distance p (age 0 w)-startup p j
def initial (w : Word) (i : Int) (j : Nat) :=
  slide (run (stock p) (layout p w j)) i

theorem aligned (w : Word) (i : Int) (j : Nat) :
    run (initial p w i j) (startup p j)=GuardPier.load p (age 0 w) i := by
  have l : startup p j≤distance p (age 0 w) := by
    have h := Nat.mul_pos (speed p) (show 0<age 0 w by rw [age];simp)
    unfold startup distance
    omega
  rw [initial,slideRun,←run_add,layout,Nat.sub_add_cancel l]
  rfl

def code (f : Word → Word) (g : Word → Int) (k : Word → Nat) :=
  GuardPier.translate (plate p (fun u => layout p (f u) (k u))) g

theorem encoded (f : Word → Word) (g : Word → Int) (k : Word → Nat) (u : Word) :
    (code p f g k).row u=initial p (f u) (g u) (k u) := by
  rw [code,GuardPier.translation,plateRow]
  rfl

end Rule30.Copper.GuardLock
