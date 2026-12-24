import Rule30.Basic

/-! Geometry shared by a single selector and nested instructions. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
set_option Elab.async false

def compensate (r : Nat) := (6*(52-(17+4*r)%29))%29
def width (r : Nat) := 3037+481*r+715*compensate r
def boot (r : Nat) := 2181+344*r+488*compensate r

/-- Whole 29-tick cycles consumed before the following word. -/
def fee (r : Nat) := boot r/29

/-- Distance west in the laboratory frame before the conditional charge. -/
def drift (r : Nat) := width r-boot r

theorem quietCost (r : Nat) : 29*fee r=boot r := by
  unfold fee boot compensate
  omega

theorem padCount (r : Nat) : compensate r=(7+5*r)%29 := by
  unfold compensate
  omega

theorem cycleWidth (r : Nat) :
    width r = drift r+29*fee r ∧ 29*r+2<drift r := by
  rw [quietCost]
  unfold drift boot width
  omega

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
