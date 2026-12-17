# A self-timed courier receiver on one Rule 30 column

Watch **site −884 alone**. Start at any tick from the launch through
14,521 ticks after the start of the penultimate hop. The number of
remaining hops is unknown. At each tick use samples a,b,c,d separated
from the oldest by 0, 64,360, 64,361 and 128,720 ticks, respectively.

1. Wait for the first window where c differs from a XOR (b OR d).
2. Wait another 22,148 ticks from the last sample of that window.
   The raw sensor bit is the delivered payload.
3. More copies follow at intervals of 68,144 ticks.

For a [masked launch](../../../Rule30/DoubleRelayBobbinTrackPostMask.lean)
at T with k ≥ 2 hops, the five sites starting at 160+k read 01u0b.
Both inputs may vary independently. The payload is u AND b.
[Cue.first](../../../Rule30/DoubleRelayBobbinTrackPostCueStart.lean) puts
the first violating window's **completion** at T + 64,360k + 14,521
for all four inputs. [Listen](../../../Rule30/DoubleRelayBobbinTrackPostCueListen.lean)
proves extraction with no k, schedule or branch supplied to the test.

## Actual generated inputs

[Read](../../../Rule30/DoubleRelayBobbinTrackPostCueRead.lean) proves this
directly for every selected flight on the single infinite
[Resume row](../post_resume/README.md), including
its two separate interventions. Flipping only the input at launch
changes the reported value to u AND (NOT b). Flipping only the permit
gives (NOT u) AND b. The first violating window does not move. In
round n any copy from 0 through n works.

The launch still needs its western preparation. The Resume limit
has an aperiodic west. Monitoring must start inside the stated
interval for each flight. The test does not classify arbitrary
windows before that interval or after delivery.

## Why a four-sample check is enough

The [lane](../../../Rule30/DoubleRelayBobbinTrackPostCueLane.lean),
[collector](../../../Rule30/DoubleRelayBobbinTrackPostCueCover.lean) and
[hop](../../../Rule30/DoubleRelayBobbinTrackPostCueHop.lean) proofs extend
the same western trace across every intermediate tick of a courier
command, including the last hop. Arbitrary data beyond the eastern
register cannot reach the observed cells. A continuing courier shifts
this trace one site west every 64,360 ticks. Applying Rule 30 to three
adjacent cells gives exactly the four-sample
[identity](../../../Rule30/DoubleRelayBobbinTrackPostCueDrift.lean).

At receipt plus 14,520 the [terminal receiver](../post_seam/README.md)
first changes the last sample relative to that continuation. At this
tick b in the four-sample test is one, masking the change. One tick
later b is zero. The last sample still differs, so this window signals.

The [second disagreement](../../../Rule30/DoubleRelayBobbinTrackPostCueSecond.lean)
comes from the cell immediately behind the advancing boundary. Its
[XOR recurrence](../../../Rule30/DoubleRelayBobbinTrackPostCueFringe.lean)
toggles whenever the common bit just ahead is zero. Each 101-tick
period contains 48 zeros. Thirteen such periods preserve the difference
between an explicitly checked terminal panel bit and its continuing
counterpart. [Tandem](../../../Rule30/DoubleRelayBobbinTrackPostCueTandem.lean)
transfers this comparison to the actual port.

## Verification

The [replay](double_relay_bobbin_track_post_cue.py) scans every
ordinary tick of the column. Two hops produce a cue at 143,241
and data at 165,389. Three hops produce a cue at 207,601 and the
first retry at 297,893. The tests include both edits, all input
pairs, nonblank eastern data and delayed arming.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostCueRead
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_post_cue
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_cue.py -v
```
