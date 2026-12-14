import Rule30.ForwardRoutesMasks

namespace Rule30.ForwardRoutes
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem check0 : Checked 0 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check1 : Checked 1 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check2 : Checked 2 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check3 : Checked 3 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check4 : Checked 4 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check5 : Checked 5 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check6 : Checked 6 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

theorem check7 : Checked 7 := by
  constructor
  · unfold Early
    decide +kernel
  · unfold Packed
    decide +kernel

end Rule30.ForwardRoutes
