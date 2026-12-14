import Rule30.CompassPrefixes

/-!
Two concrete programs with the same counter, gate and detector. The
detector reads every intermediate tick as well as all twelve samples.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 120000000

theorem quiet : Programmed 0 68012 :=
  programmed ((correct 68012 12).symm.trans (by decide +kernel))

theorem last : Programmed 1 19449 :=
  programmed ((correct 19449 12).symm.trans (by decide +kernel))

theorem no_report (u : Nat) (h : u < 31608) :
    ¬ alarm.fires (run (input 68012) u) := by
  rw [quiet.2 u h]
  simp

theorem first (u : Nat) (h : u < 31608) :
    alarm.fires (run (input 19449) u) ↔ u = 29927 := by
  rw [last.2 u h]
  constructor
  · rintro ⟨k,hk,rfl,b⟩
    by_cases e : k = 11
    · omega
    have z := Nat.testBit_lt_two_pow (show 1<2^(11-k) from
      Nat.lt_of_lt_of_le (show 1<2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z] at b
    contradiction
  intro e
  exact ⟨11,by decide,e,by decide⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix
