import Rule30.WatchHeadSplitPulse
import Rule30.Crossing.Phases

/-!
An edit at the actual write controls every subsequent use of the
adjacent XOR. It can change the decision to continue scanning beyond
the high tap. Intervening sites may be in different states at other
times. All these statements compare ordinary evolutions after an edit.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)
open PhaseReader (atSite shift)

variable (e : Train)

def keepAbove (k n : Nat) (y : Row) :=
  ∀ i>e.ray k, y i = frame (e.install n) (e.duration k) i

def afterWrite (k : Nat) (y : Row) (r : Nat) :=
  frame y (e.spacing k - e.duration k + e.spacing k*r)

theorem repeat_gate {k : Nat} (pos : 0<k) {n : Nat} (z : low k n=0)
    {y : Row} (u : keepAbove e k n y) (r : Nat) :
    let x := afterWrite e k y r
    let q := y (e.ray k) ^^ odd r
    e.Armed k x ∧ x (e.ray k) = q ∧
    frame x 1 (e.ray k-1) = (x (e.ray k-1) ^^ q) ∧
    (Reaches x e.site (e.distance k+1) ↔ q=false) := by
  have h := (active e k n z).transfer u
  let w := frame y (e.spacing k - e.duration k)
  have g : e.Armed k w := h.1
  have b : w (e.ray k) = y (e.ray k) := g.read.symm.trans h.2
  dsimp only [afterWrite]
  rw [Ruler.add]
  have a := g.always r
  have t := a.read.symm.trans (g.forever r)
  rw [b] at t
  refine ⟨a,t,(gate e pos a).trans (by rw [t];rfl),?_⟩
  rw [odd,←t,←a.read]
  constructor
  · exact fun q => q _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds k).1) (by omega)
  intro eq j p lt
  by_cases c : j=e.distance k
  · rwa [c]
  exact a.reaches _ p (by omega)

def put (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

/-- Physical row at the edit tick. -/
def change (k n : Nat) (v : Bool) :=
  put (run (e.install n) (e.duration k)) (e.ray k+e.duration k) v

theorem change_at (k n : Nat) (v : Bool) :
    let y := atSite (change e k n v) (e.duration k)
    keepAbove e k n y ∧ y (e.ray k) = v := by
  constructor
  · intro i hi
    rw [atSite,change,put,if_neg (by omega),frame,Int.add_comm]
  rw [atSite,change,put,if_pos (by omega)]

theorem unedited (k n : Nat) (z : low k n=0) :
    change e k n (direction k n) = run (e.install n) (e.duration k) := by
  have f := (first e k n z).2.2.1
  change run (e.install n) (e.duration k) (e.ray k+e.duration k)=_ at f
  funext i
  rw [change,put]
  split
  · subst i;exact f.symm
  rfl

/-- A change at one physical location. Both values,
at the same write tick, choose the next physical XOR action. -/
theorem physical {k : Nat} (pos : 0<k) {n : Nat} (z : low k n=0) (v : Bool) :
    let y := change e k n v
    let t := e.spacing k - e.duration k
    let j := e.ray k + e.spacing k
    run y t j = v ∧ run y (t+1) j = (run y t (j-1) ^^ v) := by
  have h := change_at e k n v
  have a := repeat_gate e pos z h.1 0
  dsimp only [afterWrite] at a
  rw [Nat.mul_zero,Nat.add_zero,h.2,show odd 0=false by decide,Bool.xor_false] at a
  have f := a.2.1
  have g := a.2.2.1
  rw [←Ruler.add] at g
  simp only [frame,shift] at f g
  have b := (e.timely k).2.1
  rw [show (e.duration k:Int)+(e.ray k+↑(e.spacing k-e.duration k:Nat)) =
    e.ray k+e.spacing k by omega] at f
  rw [show (e.duration k:Int)+(e.ray k-1+↑(e.spacing k-e.duration k+1:Nat)) =
    e.ray k+e.spacing k by omega,
    show (e.duration k:Int)+(e.ray k-1+↑(e.spacing k-e.duration k:Nat)) =
    e.ray k+e.spacing k-1 by omega] at g
  exact ⟨f,g⟩

end Rule30.HeadSplit
