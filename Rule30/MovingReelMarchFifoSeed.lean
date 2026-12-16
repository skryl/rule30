import Rule30.MovingReelMarchFifoRun

/-!
The installer sees the gate stream and two literal inputs. All
finite programs use one pair of exterior backgrounds. An eventually
periodic stream has its own common eventually periodic western field.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Program boot skip finite)
open Cache (At)
open Center.Reverse (word)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

def seed (a b : Bool) : Row := fun j=>
  if j=12 then a else if j=11 then b else
    if 0≤j ∧ j<24 then (0x94577:Nat).testBit j.toNat else false

def script (f : Gates) (n : Nat) := List.ofFn (fun j : Fin (slot n)=>cell f j.val)
def tape (f : Gates) (n : Nat) := finite (script f n)

variable {f : Gates} {n k d : Nat} {a b : Bool}

theorem initial (a b : Bool) : word (seed a b) 0 24=source a b := by
  cases a <;> cases b <;> decide +kernel

theorem independent (p : Program) (a b u v : Bool) (j : Int) (h : j≠11) (g : j≠12) :
    boot p (seed a b) j=boot p (seed u v) j := by simp only [boot,seed,if_neg g,if_neg h]

theorem blank (p : Program) (a b : Bool) (j : Int) (h : 24≤j) : boot p (seed a b) j=false := by
  simp [boot,seed,show ¬j<0 by omega,show ¬j<24 by omega,show j≠11 by omega,show j≠12 by omega]

theorem literal (p : Program) (a b : Bool) : boot p (seed a b) 12=a ∧ boot p (seed a b) 11=b :=
  by simp [boot,seed]

theorem length (f : Gates) (n : Nat) : (script f n).length=slot n := by simp [script]

theorem matchesTape (f : Gates) (h : k≤n) : Fits (tape f n) f k := by
  intro i l
  have g : i<(script f n).length := by rw [length];unfold slot at *;omega
  rw [tape,finite,List.getElem?_eq_getElem g]
  simp only [script,List.getElem_ofFn]

theorem finiteRun (f : Gates) (a b : Bool) (h : k≤n) :
    At (tape f n) (boot (tape f n) (seed a b)) (slot k) 24
      (pair (stream f a b k) (stream f a b (k+1))) :=
  runPair (At.start (initial ..) _) (matchesTape f h)

theorem fixed (f : Gates) (n : Nat) (a b : Bool) (j : Int)
    (h : j< -845*↑(slot n)) : boot (tape f n) (seed a b) j=bit (252+j) := by
  apply Drive.fixed (w:=script f n)
  · rw [length];exact (finiteRun f a b (Nat.le_refl n)).west
  rw [length];exact h

theorem period (l : 0<d) (h : ∀i,n≤i → f (i+d)=f i) :
    Drive.Period (program f) (slot n) (5*d) := by
  refine ⟨by omega,?_⟩
  funext i
  have e : (slot n+5*d+i-2)/5=(slot n+i-2)/5+d := by unfold slot;omega
  have g : (slot n+5*d+i-2)%5=(slot n+i-2)%5 := by unfold slot;omega
  rw [skip,skip,program,program,cell,cell,if_neg (by unfold slot;omega),
    if_neg (by unfold slot;omega : ¬slot n+i<2),e,g,h _ (by unfold slot;omega)]

theorem periodic (l : 0<d) (h : ∀i,n≤i → f (i+d)=f i) :
    ∃s r : Nat,0<r ∧ s+r≤2^(52*(slot n+5*d)) ∧
      ∀z j,j≤(-1:Int)-39*↑(slot n+5*d:Nat)-s → boot (program f) z (j-r)=boot (program f) z j := by
  have lo := (forever (initial false false) f n).west
  have hi := (forever (initial false false) f (n+d)).west
  rw [show slot (n+d)=slot n+5*d by unfold slot;omega] at hi
  exact Drive.common (period l h) lo hi

end Rule30.MovingReel.March.Fifo
