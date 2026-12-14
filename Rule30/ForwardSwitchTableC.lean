import Rule30.ForwardSwitchTableB

namespace Rule30.ForwardSwitch

/- Independent kernel checks for phase classes 16 through 23. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem check16 : Valid 16 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check17 : Valid 17 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check18 : Valid 18 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check19 : Valid 19 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check20 : Valid 20 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check21 : Valid 21 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check22 : Valid 22 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check23 : Valid 23 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

end Rule30.ForwardSwitch
