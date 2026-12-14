import Rule30.ForwardSwitchTableA

namespace Rule30.ForwardSwitch

/- Independent kernel checks for phase classes 8 through 15. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem check8 : Valid 8 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check9 : Valid 9 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check10 : Valid 10 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check11 : Valid 11 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check12 : Valid 12 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check13 : Valid 13 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check14 : Valid 14 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

theorem check15 : Valid 15 := by
  constructor
  · unfold Local Both
    decide +kernel
  · unfold Ending
    decide +kernel

end Rule30.ForwardSwitch
