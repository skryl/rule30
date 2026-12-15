import Rule30.HiddenTileReedRead
import Rule30.HiddenTileMastVeto

/-! Independent single-site edits. On 11 a writer or child edit
preserves the entire first train and erases the second one.
Editing only the initial tap leaves the generated train. -/
namespace Rule30.HiddenTile.Reed
open Mast (detector altered writing reading site)

def history (x : Row) (d j t : Nat) :=
  if t<d then run x t else run (altered x d j) (t-d)

def erased (a : Bool) (x : Row) (d j n : Nat) :=
  (∀ t,detector.fires (history x d j t) ↔ early a t=true) ∧
  Mast.Stored false (history x d j 4225) n

theorem erased_of_veto {a : Bool} {z d j n : Nat}
    (l : d≤4225) (g : veto a z d j n=true) :
    erased a (row z) d j n := by
  obtain ⟨p,h⟩ := suppressed l g
  constructor
  · intro t
    rw [history]
    split
    · rename_i v
      exact (p _ v).1
    rename_i v
    rw [h.reports l,show d+(t-d)=t by omega,Train,early_iff]
    simp
  rw [history,if_neg (by omega)]
  exact h.2

def afterWriter (a : Bool) : Nat := if a then 98 else 14
def afterChild (a : Bool) : Nat := if a then 98 else 602

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem writerCheck : ∀ a : Bool,
    veto a (seed a true) (writing a) (site a) (afterWriter a)=true := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem childCheck : ∀ a : Bool,
    veto a (seed a true) (reading a) 849 (afterChild a)=true := by
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
theorem firstCheck : veto false (seed true false) 0 77 238=true := by
  decide +kernel

theorem writer (a : Bool) :
    erased a (start a true) (writing a) (site a) (afterWriter a) :=
  erased_of_veto (by cases a <;> decide) (writerCheck a)

theorem child (a : Bool) :
    erased a (start a true) (reading a) 849 (afterChild a) :=
  erased_of_veto (by cases a <;> decide) (childCheck a)

theorem first :
    erased false (start true false) 0 77 238 := erased_of_veto (by decide) firstCheck

theorem retained (t : Nat) :
    detector.fires (history (start true true) 0 77 t) ↔ ∃ k,t=4710+14*k := by
  rw [history,if_neg (by omega),Nat.sub_zero,altered,run,
    show (↑(77:Nat):Int)=77 by decide,firstBit,reports,Train]
  simp [delay]

end Rule30.HiddenTile.Reed
