import Rule30.HiddenTileDifferenceInstall

/-!
A direct two-sided count test. The pulse can arrive early, on time
or late. Only a tie prevents the stationary nine-cell report.
Duplicating each bit and setting the threshold to the original
length gives a test of unequal populations with no pair expansion.
-/
namespace Rule30.HiddenTile.Difference

def firstAt (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀ u, detector.fires (run x u) → t≤u

theorem correct (k : Nat) (w : List Bool) :
    detector.eventually ((code k).row w) ↔ w.count true≠k := by
  rw [encoded]
  have e := upper k w
  have l := lower k w
  constructor
  · rintro ⟨t,f⟩ h
    exact silent e l h t f
  intro h
  by_cases a : w.count true<k
  · exact ⟨_,earlyHit e a⟩
  exact ⟨_,lateHit e l (by omega)⟩

theorem reading (k : Nat) (w : List Bool) (t : Nat) :
    firstAt ((code k).row w) t ↔
      (w.count true<k ∧ t=Balance.arrival w) ∨
      (k<w.count true ∧ t=stop k w.length+16) := by
  rw [encoded]
  have e := upper k w
  have l := lower k w
  constructor
  · rintro ⟨a,b⟩
    by_cases f : w.count true<k
    · exact .inl ⟨f,Nat.le_antisymm (b _ (earlyHit e f))
        (Nat.le_of_not_gt fun u => beforeEarly e f u a)⟩
    by_cases g : k<w.count true
    · exact .inr ⟨g,Nat.le_antisymm (b _ (lateHit e l g))
        (Nat.le_of_not_gt fun u => beforeLate e l g u a)⟩
    exact (silent e l (by omega) t a).elim
  rintro (⟨a,rfl⟩|⟨b,rfl⟩)
  · exact ⟨earlyHit e a,fun _ g => Nat.le_of_not_gt fun u => beforeEarly e a u g⟩
  exact ⟨lateHit e l b,fun _ g => Nat.le_of_not_gt fun u => beforeLate e l b u g⟩

def twice (w : List Bool) := w.flatMap fun b => [b,b]

theorem doubled (w : List Bool) :
    (twice w).length=2*w.length ∧ (twice w).count true=2*w.count true := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    unfold twice at *
    rw [List.flatMap_cons,List.length_append,List.count_append,ih.1,ih.2]
    cases b <;> simp <;> omega

def nonzero : Encoding where
  left := west
  right := Station.code.right
  start := fun w => base w.length (twice w).length
  data := fun w => patch w.length (twice w)

theorem unequal (w : List Bool) :
    detector.eventually (nonzero.row w) ↔ 2*w.count true≠w.length := by
  change detector.eventually ((code w.length).row (twice w)) ↔ _
  rw [correct,(doubled w).2]

theorem unequalReading (w : List Bool) (t : Nat) :
    firstAt (nonzero.row w) t ↔
      (2*w.count true<w.length ∧ t=1224+14280*w.length+2652*w.count true) ∨
      (w.length<2*w.count true ∧ t=1274+15606*w.length) := by
  change firstAt ((code w.length).row (twice w)) t ↔ _
  rw [reading,Balance.arrival,stop,(doubled w).1,(doubled w).2]
  omega

end Rule30.HiddenTile.Difference
