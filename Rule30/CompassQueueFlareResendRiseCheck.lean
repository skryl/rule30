import Rule30.CompassQueueFlareResendRise

/-! Kernel checks for the 75-tick window. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def cp0 : Nat := riseInitial%
private theorem ready0 : test 0=cp0 := by decide +kernel

private def cp9 : Nat := riseCheckpoint% cp0 0 9
private theorem step9 : segment 0 cp0 9=cp9 := by decide +kernel
private theorem ready9 : test 9=cp9 := join ready0 step9

private def cp18 : Nat := riseCheckpoint% cp9 9 9
private theorem step18 : segment 9 cp9 9=cp18 := by decide +kernel
private theorem ready18 : test 18=cp18 := join ready9 step18

private def cp27 : Nat := riseCheckpoint% cp18 18 9
private theorem step27 : segment 18 cp18 9=cp27 := by decide +kernel
private theorem ready27 : test 27=cp27 := join ready18 step27

private def cp36 : Nat := riseCheckpoint% cp27 27 9
private theorem step36 : segment 27 cp27 9=cp36 := by decide +kernel
private theorem ready36 : test 36=cp36 := join ready27 step36

private def cp45 : Nat := riseCheckpoint% cp36 36 9
private theorem step45 : segment 36 cp36 9=cp45 := by decide +kernel
private theorem ready45 : test 45=cp45 := join ready36 step45

private def cp54 : Nat := riseCheckpoint% cp45 45 9
private theorem step54 : segment 45 cp45 9=cp54 := by decide +kernel
private theorem ready54 : test 54=cp54 := join ready45 step54

private def cp63 : Nat := riseCheckpoint% cp54 54 9
private theorem step63 : segment 54 cp54 9=cp63 := by decide +kernel
private theorem ready63 : test 63=cp63 := join ready54 step63

private def cp72 : Nat := riseCheckpoint% cp63 63 9
private theorem step72 : segment 63 cp63 9=cp72 := by decide +kernel
private theorem ready72 : test 72=cp72 := join ready63 step72

private def cp75 : Nat := riseCheckpoint% cp72 72 3
private theorem step75 : segment 72 cp72 3=cp75 := by decide +kernel
private theorem ready75 : test 75=cp75 := join ready72 step75

theorem certified : (start &&& test 75)=start := by
  rw [ready75]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
