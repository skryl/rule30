# One stationary detector covers every first failure

Check **11001 at sites −4 through 0 every tick**. Choose any integer j ≥ 16.
Initially copy the [Drum field](../drum/README.md) C at every i < j+9.
The rest of the row is arbitrary.

[Drum.responds and Drum.receives](../../../Rule30/HiddenTileDrumFull.lean)
prove the equivalence of these three events on that ordinary Rule 30 orbit.

* The fixed detector ever fires.
* At some tick t, C(t,j−1) = 0 and site j differs from C(t,j).
* At some tick, site j−1 differs from its field value.

The initial copy gives nine protected ticks. **No phase condition or
subsequent protection hypothesis is required.** A source can keep
the detector silent indefinitely exactly by passing the stated tests.
There is a [further obstruction](../drum_decision/README.md).
For this protected installation any Fast Queue clock triggers the
detector, even when the source never marks a head.

## Timing of the first report

Let t be the first failed test at j. [Drum.continuous](../../../Rule30/HiddenTileDrumFull.lean)
proves that the **first** report tick u satisfies

~~~text
t + 7j − 84 ≤ u ≤ t + 7j + 22
u mod 91 ∈ {0, 71}.
~~~

The two possible phases come from distinct signals moving one site
west every seven ticks. The [original front](../../../Rule30/HiddenTileDrumFront.lean)
gives phase 0. The [second front](../../../Rule30/HiddenTileDrumEcho.lean)
launches from 01100 at positions k through k+4 when s+7k ≡ 63 mod 91
and everything strictly west of k still agrees with C at tick s.
It reaches the detector at s+7(k+1)+1. Both signals tolerate any
continuation to the east.

## Why the local checks suffice

At any first failed test the entire half-line i < j agrees with C.
[The kernel certificate](../../../Rule30/HiddenTileDrumCover.lean) contains
777 nodes, covering every eligible phase and both launch mechanisms.

* 247 branches split on the next unknown bit.
* 436 forward steps compute the new first discrepancy in a short
  prefix. All earlier cells remain cold. Each step accounts for
  the detector's silence and the change in time and distance.
* 91 backward checks rule out prefixes incompatible with at most
  nine previous passing ticks. They try every pair of old eastern
  bits and reconstruct the other old bits by left permutivity.
* Three terminal cases launch a front.

The [checker](../../../Rule30/HiddenTileDrumCheck.lean) refers only to earlier
nodes and verifies every link and bound. The largest stored prefix
has twelve cells. The backward checks use facts from the given
orbit and impose no edits on it. No observation schedule, clock
input or forced boundary is part of the detector.

The optional generator uses only the Python standard library.
Its output is independently checked in Lean.

~~~sh
python3 -m research drum_absorption | cmp - Rule30/HiddenTileDrumCover.lean
~~~

[Independent orbit replays](../../../tests/python/hidden_tile/test_drum_absorption.py) exercise both
phases. For j = 27 and all zeroes from site 36 east, the first failed
test occurs at tick 62 and the first report at 253. For j = 28 with
five ones starting at site 37 and then all zeroes, the corresponding
ticks are 22 and 182.
