# A generated read after arbitrarily many writes

One fixed cyclic tag program and one fixed Rule 30 detector work for
every r ≥ 149. The rules are `(ε, 10)`, the clock stride is three and
the first generated read follows **r genuine nonempty writes**. The two
initial rows for each r differ at exactly one physical site.

Write `A = 10` and `K = 4 + 2r`. The guard tests for prefix `101` at
phase zero. The initial `100` fails that test.

| Input | Tape at command K | Future | First stationary report |
| --- | --- | --- | --- |
| `100 A^r 0` | `A^r` | empty at K + 2r | T + 72 |
| `100 A^r 00` | `0 A^r` | regenerates A forever | never |

Here `T = 1 + 2^(2K−1)` ordinary Rule 30 ticks. The receiver
looks for the same [187-bit word](../../../Rule30/QueueVetoGeneratedDetector.lean)
on sites −170 through 16 at every tick, including zero. It takes
no parameters and makes no changes.

[LoopResult](../../../Rule30/CopperLoopResult.lean) proves equivalence to
the first guarded read and to eventual queue exhaustion on this
family. The [simulation](../../../Rule30/CopperLoopSimulation.lean) uses the
guard as its stopping predicate. The short input still has 2r symbols
when the guard first holds.

## What is generated

The first three symbols are consumed without writes. Each high
in the following r pairs arrives at phase one and appends a fresh
pair. The [write theorem](../../../Rule30/CopperLoopWrites.lean) identifies
every such command at index `3 + 2j`, its surviving tape, its
unique Binary delay and its actual successor. On the short branch
the last input zero is consumed at K − 1. At K both the one and
the two following guard symbols were written by the machine.

All subsequent highs on this branch occur at phase zero and emit
nothing. One additional input zero changes the phase of every
generated high, so the long branch repeats a two-command cycle
forever. [LoopLive](../../../Rule30/CopperLoopLive.lean) proves both outcomes.

The [reader](../../../Rule30/CopperLoopRead.lean) uses the literal program
header `10`, the shape `[0,2]` and the usual initial word and row
calibration. The short input reaches command K at T. At that same
physical time the long input admits an unguarded raw parse
`01 A^(r−1)`. Its own genuine command K comes strictly later.
[LoopTime](../../../Rule30/CopperLoopTime.lean) proves these timing identities.

## How one pin reaches a common station

The [general sender](../../../Rule30/CopperLoopAlarm.lean) accepts any
command index k and any opportunity `T = 1 + w · 2^(k+301)`
for positive w. Taking k = K and `w = 2^(2r−298)` gives the
date above. The [finite patch](../../../Rule30/CopperLoopEncode.lean) lies
between fixed period-533 and blank backgrounds.

* [LoopPick](../../../Rule30/CopperLoopPick.lean) places a quiet reference at
  one of 41 offsets. If the tested moving ray stays low for all 41,
  the Rule 30 update forces 81 consecutive zeros on one row.
* [LoopStart](../../../Rule30/CopperLoopStart.lean) inverts the quiet target
  and switches only site `31 − T`. [LoopClock](../../../Rule30/CopperLoopClock.lean)
  anchors the same rank-(k+1) tap on both branches and proves the
  requisite strip return at T − 1.
* At T − 1 the returned strips differ only at site 30. At T the
  physical tap at site 31 is low on the short input. Depending on
  the reference, either the [standard](../../../Rule30/CouplerBit.lean)
  or [alternative](../../../Rule30/CopperLoopSignal.lean) sender gives
  the same packet at T + 72. The opposite input locks the station.
* [LoopPast](../../../Rule30/CopperLoopPast.lean) excludes earlier matches
  using the shifted reference and the next station west. In a
  separate diagnostic copy, restoring site 31 high at T excludes
  all high-headed parses and suppresses the report through T + 268.

## Limit and checks

The number of writes is unbounded across this family. The program
is highly restricted, and input length determines both the contact
opportunity and the outcome. The placement does not find an unknown
first mark in a general cyclic tag run.

```sh
lake build Rule30.CopperLoopResult
make orbit_fast
python3 -m research copper_loop
python3 -m unittest tests.python.copper.test_copper_loop
```

The Python tests replay the tag commands and sum their costs for
family members. Native and Python Rule 30 tests replay the station
cones for small illustrative tap ranks and the alternative sender.
The first actual family member has K = 302. The bridge from the
common initial patch through all its writes and the all-time
negative are Lean results.
