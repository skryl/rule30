import Rule30.RescanLanes

namespace Rule30.Sensor.Rescan

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

private theorem group0 : Verified 0 := by decide +kernel
private theorem group1 : Verified 1 := by decide +kernel
private theorem group2 : Verified 2 := by decide +kernel
private theorem group3 : Verified 3 := by decide +kernel
private theorem group4 : Verified 4 := by decide +kernel
private theorem group5 : Verified 5 := by decide +kernel
private theorem group6 : Verified 6 := by decide +kernel
private theorem group7 : Verified 7 := by decide +kernel
private theorem group8 : Verified 8 := by decide +kernel
private theorem group9 : Verified 9 := by decide +kernel
private theorem group10 : Verified 10 := by decide +kernel
private theorem group11 : Verified 11 := by decide +kernel
private theorem group12 : Verified 12 := by decide +kernel
private theorem group13 : Verified 13 := by decide +kernel
private theorem group14 : Verified 14 := by decide +kernel
private theorem group15 : Verified 15 := by decide +kernel


theorem verified (a : Nat) (h : a<16) : Verified a := by
  match a with
  | 0 => exact group0
  | 1 => exact group1
  | 2 => exact group2
  | 3 => exact group3
  | 4 => exact group4
  | 5 => exact group5
  | 6 => exact group6
  | 7 => exact group7
  | 8 => exact group8
  | 9 => exact group9
  | 10 => exact group10
  | 11 => exact group11
  | 12 => exact group12
  | 13 => exact group13
  | 14 => exact group14
  | 15 => exact group15
  | _+16 => omega

end Rule30.Sensor.Rescan
