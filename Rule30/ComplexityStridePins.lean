import Rule30.ComplexityStrideParity

/-!
The first two conditional complements are independent positive inputs.
At the third command this particular encoding starts mixing earlier
commands, even though its total length remains linear.
-/
namespace Rule30.Complexity.Stride.Script
open Twin
set_option Elab.async false

def pairCode (a b : Bool) : Frame
  | 0 => true
  | 1 => a
  | 2 => a
  | 3 => false
  | 4 => a
  | _ => b

def cmd (a b : Bool) (i : Nat) := if i=0 then a else b

theorem firstSix (d : Nat → Bool) (i : Nat) (l : i<6) :
    sheet (drive d) 0 i=pairCode (d 0) (d 1) i := by
  have eq : sheet (drive d) 0 i=sheet (drive (cmd (d 0) (d 1))) 0 i := by
    apply bounded
    intro j _ p
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> rfl
  rw [eq]
  have t (a b : Bool) (i : Nat) (l : i<6) :
      sheet (drive (cmd a b)) 0 i=pairCode a b i := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [sheet,lane,Nat.reduceAdd,Nat.reduceSub] <;> cases a <;> cases b <;> rfl
  exact t _ _ i l

theorem seventh (d : Nat → Bool) :
    sheet (drive d) 0 6 = (d 0 || !d 1) := by
  have eq : sheet (drive d) 0 6=sheet (drive (fun j =>
      if j=0 then d 0 else if j=1 then d 1 else d 2)) 0 6 := by
    apply bounded
    intro j _ p
    rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> rfl
  rw [eq]
  have t (a b c : Bool) : sheet (drive (fun j =>
      if j=0 then a else if j=1 then b else c)) 0 6 = (a || !b) := by
    simp only [sheet,lane,Nat.reduceAdd,Nat.reduceSub]
    cases a <;> cases b <;> cases c <;> rfl
  exact t _ _ _

theorem two {x : Row} {u : Int} {v a b : Bool} (g : Pair x u false v)
    (h : First x (u-2) (pairCode a b) 6) :
    Pair (run x 2) (u-1) true (v ^^ a) ∧
    Pair (run x 4) (u-2) false (v ^^ a ^^ b) := by
  have p : First x (u-2) (sheet (drive (cmd a b)) 0) (3*2) := by
    intro i l
    rw [firstSix _ _ l]
    exact h i l
  exact ⟨execute g p (t:=1) (by decide),execute g p (t:=2) (by decide)⟩

end Rule30.Complexity.Stride.Script
