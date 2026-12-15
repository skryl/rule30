import Rule30.QuickStopChordStable

/-! One initial bit per alternative, with a common finite prefix
and arbitrary continuation. No future bit of the row is supplied. -/
namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxRecDepth 6000
set_option exponentiation.threshold 16384

def flip (b : Bool) (i : Nat) (x : Row) : Row :=
  fun j => if j=↑(site b i) then !(x j) else x j

set_option maxHeartbeats 4000000 in
private theorem limits : ∀b,∀j : Fin (total b),
    21≤site b j.val ∧ site b j.val≤27+11*waits b j.val ∧ waits b j.val≤settle b ∧
    (j.val+1<total b → date b j.val<date b (j.val+1)) := by
  decide +kernel

variable {b : Bool} {i : Nat} {x : Row} (h : i<total b)
include h

theorem address :
    21≤site b i ∧ site b i≤27+11*waits b i ∧ waits b i≤settle b := by
  obtain ⟨p,q,r,_⟩ := limits b ⟨i,h⟩
  exact ⟨p,q,r⟩

omit h in
theorem sorted {j : Nat} (m : i<j) (u : j<total b) : date b i<date b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := (limits b ⟨j,by omega⟩).2.2.2 u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with g|rfl
    · exact Nat.lt_trans (ih g (by omega)) a
    exact a

theorem single (x : Row) (j : Int) :
    flip b i x j≠x j ↔ j=↑(site b i) := by
  have := address h
  by_cases e : j=↑(site b i) <;> simp [flip,e]

theorem prepared (g : On b x) :
    Primed (flip b i x) ∧ Upper (flip b i x) (27+11*waits b i) (letter b i) := by
  have p := address h
  refine ⟨⟨fun j => ?_,?_⟩,?_⟩
  · rw [flip,if_neg (by omega)]
    exact g.1.1 j
  · rw [←g.1.2]
    apply Twenty.equal_mod
    intro j f
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,flip,if_neg (by omega)]
  intro j q
  rw [flip,g.2 j (by unfold width;omega),letter,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : j=site b i-1
  · rw [if_pos (by omega),decide_eq_true e.symm,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (Ne.symm e),Bool.xor_false]

end Rule30.Quick.Stop.Free.Port.Chord
