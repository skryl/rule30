import Rule30.TransitSpool

/-!
Two independent cells for every tick on a left-moving path.
Each setting uses a distinct right-moving ray. Prescribing these
cells costs a finite west patch, independent of the selector and
of every cell to its east.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)
open Spool (back)

def cell (i : Nat) : Int := -3-↑i
def slot (x : Row) (i : Nat) := frame x (i/2) (cell i)
def turn (x : Row) (i : Nat) : Row := fun j =>
  if j=cell i then !x j else x j

def load (v : Nat → Bool) : Nat → Row
  | 0 => fun _ => false
  | i+1 =>
    let x := load v i
    if slot x i=v i then x else turn x i

def code (v : Nat → Bool) (k : Nat) := back (load v k)

variable {x y : Row} {i j k : Nat} {v : Nat → Bool}

theorem right (x : Row) (i : Nat) : Rightmost (turn x i) x (cell i) := by
  constructor
  · simp [turn]
  intro z h
  simp [turn,Int.ne_of_gt h]

theorem change (x : Row) (i : Nat) : slot (turn x i) i≠slot x i :=
  (Ruler.front (right x i) (i/2)).1

theorem untouched (l : j<i) (x : Row) : slot (turn x i) j=slot x j :=
  (Ruler.front (right x i) (j/2)).2 _ (by unfold cell;omega)

theorem prepared (l : i<k) (v : Nat → Bool) : slot (load v k) i=v i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [load]
    by_cases e : i=k
    · subst i
      split
      · assumption
      next h =>
        exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _
          (change _ _) h
    split
    · exact ih (by omega)
    rw [untouched (by omega)]
    exact ih (by omega)

def Holds (x : Row) (v : Nat → Bool) (k : Nat) :=
  ∀ i, i<k → x (cell i)=code v k i

theorem delivered (h : Holds x v k) (l : i<k) : slot x i=v i := by
  rw [←prepared l v]
  apply light_cone
  intro z m u
  unfold cell at m u
  have w := h (-3-z).toNat (by omega)
  rw [code,back,cell,show (-3:Int)-↑(-3-z).toNat=z by omega] at w
  exact w

def Ready (x : Row) (v : Nat → Bool) (k : Nat) :=
  ∀ i, i<k → slot x i=v i

theorem Holds.ready (h : Holds x v k) : Ready x v k :=
  fun _ l => delivered h l

end Rule30.Transit.Fetch
