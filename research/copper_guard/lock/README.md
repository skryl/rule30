# One edit during a generated write vetoes the verdict forever

[Guard Boundary](../boundary/README.md) runs the fixed eight-rule
Track compilation of a two-counter comparison and catches a generated
high at one stationary site. An isolated edit at that launch suppresses
the first alarm, with later reports still possible.

Here a **finite-state observer of just site zero** makes an irreversible
decision. On every positive input there is a single-cell edit strictly
inside the selected write that both keeps this observer silent forever
and destroys every later scheduled parse at its intended rank, for every
candidate tape at that rank. Ordinary execution never performs an edit.

## What the station reads

After skipping tick zero, shift one bit from site zero into a fixed
window each tick. Use the previous arming test. Some bit among the
oldest eleven must be high and the newest bit must differ from the one
eleven ticks earlier. On the very first such window the receiver locks.

* Even final tick of this window gives a permanent yes.
* Odd final tick gives a permanent no.
* Without any such window the receiver stays quiet.

The receiver's parity bit toggles internally. It gets no rank, phase,
deadline or counter values. This finite observer has memory. Its latch
is separate from the autonomous Rule 30 row.

## Why the one-tick shift is possible

Follow the genuine phase-two high from its launch on a rightgoing ray.
After the physical pop and before its eight-bit write has finished,
the higher rays agree with the reference. The next ray to the east must
be low within 143 ticks. Consider two diagnostic runs. Each changes just
one bit on the selected ray, the first when this neighbor is low and the
second one tick later, one site farther east.

* Both disturbances travel east at unit speed and reverse the same
  decisive reading, with every earlier station reading unchanged.
* The two altered histories disagree exactly one ray behind the changed
  ray at their rightmost difference. The low neighbor makes this an
  immediate consequence of the Rule 30 update.
* One of the two histories must have its first armed loss exactly one
  tick later than the unedited orbit. Its one-bit edit vetoes the
  receiver forever. The proof allows later raw heartbeat losses.
* At every subsequent genuine launch time, including exhaustion,
  the perturbed ray contradicts the low age digits required by the
  expected command rank. No replacement tape at that rank can fit.

## Preparation and limits

Use the same placement as Boundary. Start zero or one tick earlier to
make the first armed loss even on positive comparisons. The choice is
the parity of the calibrated tap's distance from zero at the selected
rank. It depends on the fixed clock and initial input lengths. No later
command state is supplied. Computing the calibration can be very costly.

For X > Y, the initial tape and a complete generation of writes have
finished by the first verdict. For X ≤ Y, the original clock never
has an armed loss and the tape grows past every bound. The same phase
calibration and receiver work for both cases.

This family still selects a particular write through initial geometry.
An unrestricted, unknown-time terminal signal remains open.

[Observer](../../../Rule30/CopperGuardLockLatch.lean) ·
[Pair of edits](../../../Rule30/CopperGuardLockShift.lean) ·
[Writing interval](../../../Rule30/CopperGuardLockWrite.lean) ·
[Parse loss](../../../Rule30/CopperGuardLockLoss.lean) ·
[Exact decision](../../../Rule30/CopperGuardLockResult.lean) ·
[Combined result](../../../Rule30/CopperGuardLockPhysical.lean)

```sh
lake build Rule30.CopperGuardLockPhysical
```
