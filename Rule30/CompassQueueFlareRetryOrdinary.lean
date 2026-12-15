import Rule30.CompassQueueFlareRetryScan

/-! The same detector reports 10 and 01 at different times.
On 11 it reports precisely twice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet

variable (a b : Bool)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem verified : scan a b 3465 0 (seed (fuel a b))=true := by
  cases a <;> cases b <;> decide +kernel

theorem exact (t : Nat) : alarm.fires (run (start a b) t) ↔
    (a=true ∧ t=221) ∨ (b=true ∧ t=2936) := by
  simpa only [Nat.zero_add] using
    checked (normal (fuel a b)) (beginTop _) (verified a b) t

theorem early : alarm.fires (run (start a b) 221) ↔ a=true := by rw [exact];simp
theorem late : alarm.fires (run (start a b) 2936) ↔ b=true := by rw [exact];simp

theorem eventual : alarm.eventually (start a b) ↔ (a || b)=true := by
  constructor
  · rintro ⟨t,h⟩
    rcases (exact a b t).mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  intro h
  rcases Bool.or_eq_true_iff.mp h with e|e
  · exact ⟨221,(early a b).mpr e⟩
  exact ⟨2936,(late a b).mpr e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
