import Rule30.TwoColumnRegionCheck

/-! A twelve-label example with two successive doubling loops.
The first pair of regions increases the input to the quadratic
six-label transfer. The global incremental restriction fails. -/
namespace Rule30.Two.Column.Path.Region.Cascade
open Reach
open Ray (Table Label State)

def table : Table 11 := fun q =>
  match q.val with
  | 0 => .decX 1 3
  | 1 => .incY 2
  | 2 => .incY 0
  | 3 => .decY 4 6
  | 4 => .incX 5
  | 5 => .incX 3
  | 6 => .incX 7
  | 7 => .decY 6 10
  | 8 => .incY 9
  | 9 => .decX 8 7
  | 10 => .decX 9 11
  | _ => .halt

def rank (q : Label 11) := if q<3 then 3 else if q<6 then 2 else if q<11 then 1 else 0

theorem separate : ¬Transfer.pair table := by
  intro f
  have v := f.1 4 5 5 3 rfl (by decide) rfl (by decide)
  contradiction

set_option maxHeartbeats 600000 in
theorem checked : check table rank=true := by decide +kernel

theorem size : limit (m:=11) rank 0 2=435852210322588266480 := by decide +kernel

theorem start (x y : Nat) :
    let s : State 11 := ⟨0,x,y⟩
    (Sheet.simulation table).Rel s (Region.row table rank (fun _ => false) s (Path.capacity s)) :=
  accepted checked (fits _) _

end Rule30.Two.Column.Path.Region.Cascade
