import Rule30.QuickStopCadenceEdgeBase
import Rule30.QuickStopCadenceEdgeData3

/-! The width-27 graph is empty. The twenty width increases cost 493 ticks of margin on each side. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

open Aperture

theorem short {x : Row} {r : Nat} (h : High x r) : r<986 := by
  have s7 := path h
  have s8 := s7.grow (by decide) check8
  have s9 := s8.grow (by decide) check9
  have s10 := s9.grow (by decide) check10
  have s11 := s10.grow (by decide) check11
  have s12 := s11.grow (by decide) check12
  have s13 := s12.grow (by decide) check13
  have s14 := s13.grow (by decide) check14
  have s15 := s14.grow (by decide) check15
  have s16 := s15.grow (by decide) check16
  have s17 := s16.grow (by decide) check17
  have s18 := s17.grow (by decide) check18
  have s19 := s18.grow (by decide) check19
  have s20 := s19.grow (by decide) check20
  have s21 := s20.grow (by decide) check21
  have s22 := s21.grow (by decide) check22
  have s23 := s22.grow (by decide) check23
  have s24 := s23.grow (by decide) check24
  have s25 := s24.grow (by decide) check25
  have s26 := s25.grow (by decide) check26
  have s27 := s26.grow (by decide) check27
  have bad : Path g27 x 493 r := s27
  apply Nat.lt_of_not_le
  intro l
  obtain ⟨f,u⟩ := bad
  have w : f 493 < 0 := (u 493 (by decide) (by omega)).1.lt
  omega

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
