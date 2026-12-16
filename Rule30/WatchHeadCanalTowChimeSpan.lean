import Rule30.WatchHeadCanalTowChimeResult

/-! For distinct sample times at most ten ticks apart the
intact plate realizes every three-bit pattern. Eleven is the
shortest span of a forbidden triple for this oscillator. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
namespace Chime
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem any {p : Fin 137 → Prop} : (∃s,p s) ↔ ¬∀s,¬p s := by
  rw [Classical.not_forall]
  simp only [Classical.not_not]

theorem short : ∀i j : Fin 11,0<i.val → i.val<j.val →
    ∀a b c : Bool,∃s : Fin 137,
      beat s.val=a ∧ beat (s.val+i.val)=b ∧ beat (s.val+j.val)=c := by
  simp only [any]
  decide +kernel

theorem pair : ∀i : Fin 137,0<i.val →
    ∀a b : Bool,∃s : Fin 137,beat s.val=a ∧ beat (s.val+i.val)=b := by
  simp only [any]
  decide +kernel

end Chime
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
