import Rule30.ForwardSwitchPlans

namespace Rule30.ForwardSwitch

/- Independent kernel checks for phase classes 0 through 7. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem check0 : Valid 0 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check1 : Valid 1 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check2 : Valid 2 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check3 : Valid 3 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check4 : Valid 4 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check5 : Valid 5 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check6 : Valid 6 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check7 : Valid 7 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

end Rule30.ForwardSwitch
