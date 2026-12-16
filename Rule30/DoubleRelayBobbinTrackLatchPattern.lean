import Rule30.DoubleRelayBobbinTrackLatchPulse

/-! Exact positive samples in the 40-command latch orbit. A reader starting
at an unknown offset has enough information in any 60 consecutive reads.
The offset one read after a signature starts shows that 59 can fail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

private theorem first_bit (i : Nat) (h : i<8) :
    (Weave.input [false])[i]?=some true ↔ i=0 := by
  have a : ∀j : Fin 8,(Weave.input [false])[j.val]?=some true ↔ j.val=0 := by decide
  exact a ⟨i,h⟩

private theorem next_bit (P : Word) (p : Bool) (i : Nat) (h : i<12) :
    (Weave.middle (Weave.stream (machine P).compile (p,[false])))[i]?=some true ↔
      i=(if p then 6 else 2) := by
  have a : ∀b : Bool,∀j : Fin 12,
      (Weave.middle (if b then [none,some false] else [some false,none]))[j.val]?=some true ↔
        j.val=(if b then 6 else 2) := by decide
  cases p
  · exact a false ⟨i,h⟩
  · exact a true ⟨i,h⟩

private theorem half_bit (P : Word) (p : Bool) (i : Nat) (h : i<20) :
    High (Weave.start (machine P).compile (p,[false])) i ↔ i=0 ∨ i=(if p then 14 else 10) := by
  by_cases u : i<8
  · rw [High,(Timing.cut (Weave.start (machine P).compile (p,[false])) i u).2]
    exact (first_bit i u).trans (by split <;> omega)
  have v := Weave.middleAt (machine P).compile (p,[false])
  rw [show 8*(p,[false]).2.length=8 from rfl] at v
  have k : i-8<12 := by omega
  have r : i-8<(Weave.pivot (machine P).compile p
      (Weave.stream (machine P).compile (p,[false]))).tape.length := by
    cases p <;> exact k
  rw [High,show i=8+(i-8) by omega,Code.plus,v,(Timing.cut _ _ r).2]
  exact (next_bit P p (i-8) k).trans (by cases p <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega)

private theorem block (P : Word) (j : Nat) (h : j<40) :
    High (seed P) j ↔ j=0 ∨ j=10 ∨ j=20 ∨ j=34 := by
  by_cases l : j<20
  · exact (half_bit P false j l).trans (by simp;omega)
  rw [High,seed,show j=20+(j-20) by omega,Code.plus,half]
  exact (half_bit P true (j-20) (by omega)).trans (by simp;omega)

theorem high_iff (P : Word) (i : Nat) :
    High (seed P) i ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  have e : High (seed P) i ↔ High (seed P) (i%40) := by
    unfold High
    conv => lhs;rw [←Nat.div_add_mod i 40,Code.plus,cycle]
  exact e.trans (block P _ (by omega))

theorem triple_iff (P : Word) (i : Nat) :
    Triple (seed P) i ↔ i%40=0 := by
  rw [Triple,high_iff,high_iff,high_iff]
  omega

theorem full_window (P : Word) (j : Nat) :
    ∃i,j≤i ∧ i+20<j+60 ∧ Triple (seed P) i := by
  refine ⟨40*((j+39)/40),by omega,by omega,?_⟩
  rw [triple_iff,Nat.mul_mod_right]

theorem short_window (P : Word) :
    ¬∃i,1≤i ∧ i+20<1+59 ∧ Triple (seed P) i := by
  rintro ⟨i,h,l,e⟩
  rw [triple_iff] at e
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch
