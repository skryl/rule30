# A single growing Queue with unboundedly many generations

The [Growth simulation](../../../Rule30/CompassQueueFlareGrowthRun.lean)
uses one four-phase cyclic table for all depths.

| Phase | Appendant on a one |
| --- | --- |
| 0 | `101010` |
| 1 | `0100` |
| 2 | Empty |
| 3 | Empty |

The mark is a one at the head in phase 3. A fixed detector watches
**0011 at sites −2 through 1 on every ordinary tick** of Rule 30.
Each initial tape is

    (1000)^(2^d) 0b00

for d ≥ 0 and b a bit. The first command starts in phase zero.
The only change between the two source tapes is the third bit
from the end.

* For b = 1 the first mark follows d+1 complete generations and
  occurs exactly after K = 6·3^(d+1) + 4d + 5 − 4·2^(d+1) commands.
* For b = 0 the tape is unbounded in length, with a nonempty write
  every four commands after the first complete pass. There is no
  mark and the stationary detector never fires.

Every command through the positive mark and every command of the
infinite negative execution has its own genuine moving Queue launch
on the **same calibrated clock**, including all intermediate commands
of every generation. At the selected command the key samples the
physical tap for address 3K+1. In a separate diagnostic orbit a
single flip there reverses the eventual verdict.

## Source proof

A four-symbol block `1000` or `1010` emits three `10` pairs.
The tail `0100` emits itself. At generation i for 0 ≤ i ≤ d there
are 2^(d−i)·3^i blocks and one such tail. The blocks after generation
zero are `1010`. As long as the count is even, two blocks become
three and the tail keeps its phase. An odd count makes its descendant
begin in phase two. The next one in that tail is the first phase-three
one. [Growth.advances](../../../Rule30/CompassQueueFlareGrowthEpoch.lean)
gives the physical parse and silence at every generation boundary.

On the other branch the final `0000` emits nothing. The first pass
leaves 3·2^d copies of `10`. Every four commands delete two pairs
and emit three more. At step 4·(2^d+1)+4r the actual Queue contains
exactly 2·(3·2^d+r) symbols. [Growth.writing](../../../Rule30/CompassQueueFlareGrowthClock.lean)
certifies the moving reader's tape and next raw move. The reader
remains external to the stationary alarm.

## Timing and scope

This uses the [Focus installation](../flare_focus/README.md),
extended to later generations. The depth sets the common source
command count K. The encoder uses a closed arithmetic expression for
the launch age at K, with **different physical durations for the
two input bits**. The following describes that expression.

    a = 3^(d+1)
    r = (K−3)/4 − (2^d+1)
    S(n) = 38·(64^n−1)/63
    W(0) = 5 + 8·S(3·2^d+r+1)
    W(1) = 295 + 512·S(3·(floor(a/2)+1))
    n = 2^(3K)·W(b) − launch(0,input)
    t = 1024·n

S is the Queue rank of repeated `10` pairs before adding one.
[Growth.calibrated](../../../Rule30/CompassQueueFlareGrowthCode.lean) proves
this formula from the actual source tapes at the selected command.
The key opens at tick t at the data cell 159+104t. Earlier openings
and alarms are excluded. The b = 1 alarm first occurs at 315+209t.

The compiler knows which command to test and uses the input bit
in its timing formula. The key polarity is the same for both bits.
The primitive does not wait for an unplanned command. This is a
restricted growing family and a timed construction. It gives no
universality conclusion. The total [Growth.checked](../../../Rule30/CompassQueueFlareGrowthResult.lean)
maps unsupported words to a fixed silent installation. It is sound
on all words and complete on the stated family.

## Verification

    python -m research compass_queue_flare_growth --depth 6
    python -m unittest discover -s tests -p 'test_compass_queue_flare_growth.py'

The executable replays source commands and checks exact integers
against the physical timing formula. Even at depth zero the opening
times have 88 and 100 binary digits. The tests do not materialize
these patches. Detector behavior on the full ordinary rows follows
from the Lean proofs.
