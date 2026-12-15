import Rule30.ForwardLoomLensCut

/-! A common reference for both tapes. It has zero initial
age. Its parse identifies the complete input directly from the
physical initial row. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom
open ForwardLoom.Lens (stretch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (n : Nat) (b : Bool)

def reference := stretch (panel n) (select n) 0
def view (x : Row) : Row := fun i => x (i-(station n).shift)

theorem retain (z : Int) (l : (reference n).tap (address n+1)≤z) :
    view n (start n b) z=(reference n).row (launch 0 (raw n b)) z := by
  rw [reference,ForwardLoom.Lens.tap] at l
  rw [view,start,Balance.Station.initial,Int.sub_add_cancel,reference,ForwardLoom.Lens.row]
  · rfl
  rw [Balance.Station.shift]
  change (station n).ray≤z-((panel n).tap (address n+1)-(station n).ray)
  omega

theorem parse (w : Bits) (l : w.length≤size n) :
    (reference n).parse (view n (code.row (raw n b))) 0 w=true ↔ w=raw n b := by
  let c := reference n
  have d : precision 0 w≤address n+1 := by
    unfold precision address index size at *
    omega
  have g := c.parsed (n:=launch 0 (raw n b)) (j:=0) (u:=raw n b)
    (by change 0+_= _;rw [Nat.zero_add]) 0 w
  rw [eq_self_iff_true,true_and] at g
  rw [encoded,←g,Clock.parse,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro h
  rw [retain n b z]
  rcases Nat.lt_or_eq_of_le d with v|v
  · exact Int.le_trans (Int.le_of_lt ((reference n).decreasing v)) (Int.le_of_lt h)
  rw [←v];exact Int.le_of_lt h

theorem distinguish :
    (reference n).E=0 ∧ code.row (raw n true)≠code.row (raw n false) := by
  refine ⟨rfl,?_⟩
  intro h
  have g := (parse n true (raw n true) (Nat.le_of_eq (length n true))).mpr rfl
  rw [h] at g
  have e := (parse n false (raw n true) (Nat.le_of_eq (length n true))).mp g
  have m := (source n true).mpr rfl
  rw [e] at m
  exact Bool.false_ne_true ((source n false).mp m)

end Rule30.SparseTag.Ratio.Lens
