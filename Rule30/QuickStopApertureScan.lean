import Rule30.QuickStopApertureBase
import Rule30.QuickStopApertureData6

/-! Starting from all armed histories, 22 successive refinements
locate the real path through the 33-site graph. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

theorem wide {x : Row} {r : Nat} (a : Armed x) (q : Quiet x r) :
    Path graph33 x 878 r := by
  have h11 := path a q
  have h12 := h11.grow (by decide) check12
  have h13 := h12.grow (by decide) check13
  have h14 := h13.grow (by decide) check14
  have h15 := h14.grow (by decide) check15
  have h16 := h15.grow (by decide) check16
  have h17 := h16.grow (by decide) check17
  have h18 := h17.grow (by decide) check18
  have h19 := h18.grow (by decide) check19
  have h20 := h19.grow (by decide) check20
  have h21 := h20.grow (by decide) check21
  have h22 := h21.grow (by decide) check22
  have h23 := h22.grow (by decide) check23
  have h24 := h23.grow (by decide) check24
  have h25 := h24.grow (by decide) check25
  have h26 := h25.grow (by decide) check26
  have h27 := h26.grow (by decide) check27
  have h28 := h27.grow (by decide) check28
  have h29 := h28.grow (by decide) check29
  have h30 := h29.grow (by decide) check30
  have h31 := h30.grow (by decide) check31
  have h32 := h31.grow (by decide) check32
  have h33 := h32.grow (by decide) check33
  exact h33

end Rule30.Quick.Stop.Free.Port.Aperture
