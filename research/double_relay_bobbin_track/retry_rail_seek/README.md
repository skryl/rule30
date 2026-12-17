# Finding the decision by two physical readings per hold

A reader on the fixed [Rail path](../retry_rail/README.md)
can **discover the next decision ray** by comparing two raw Rule 30
bits. Give the reader the hold events starting with the second hold.
It needs no current position, tick, hold number, input length, tap
distance calculation, reference bit or second orbit.

[Seek.Hold.fixed](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekHold.lean)
gives one fixed eight-rule source for all compiled two-counter programs
and inputs. Empty reports occur arbitrarily late exactly on halting
executions. The movement and sampling still require an external clock.
The receiver uses unbounded arithmetic and one persistent integer that
can hold the pending tape. It also stores a pending bit or a vacancy.
This result concerns the external observation of a single unmodified
Rule 30 orbit.

## One operation per hold

The receiver repeatedly requests ranks 1, 2, 4, 5, 7, 8 and so on.
With integer T, let n count the odd octal digits at its low end.
Request rank i = 3n+1 when the pending slot is empty, and i = 3n+2
when it holds a bit. The [single-register layout](../retry_sparse_single/README.md)
identifies the input boundary and supplies the elapsed and append
quantities for the [two-contact phase](../retry_rail_double/README.md).

Let E be the requested phase in ticks and P the fixed panel period.
Measure at two offsets after the hold.

```
a = E mod (P · 2^(i+1))
b = a + P · 2^i
```

* Equal bits leave the entire state unchanged.
* On a mismatch, take the bit at offset a. With an empty slot, store
  the bit and keep T unchanged.
* Otherwise use the stored bit followed by the new one to decode
  the command. Report high, low or empty, update T and clear the slot.

[Seek.Hold.bounded](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekHold.lean)
proves that both readings fit before the next hold. The offsets use
only the old memory. The replay can create a new receiver from that
memory at every hold. [Seek.compact](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekAlarm.lean)
bounds T by `T < 2^(3n(1+L))` with L the maximum appendant length.
No data from rejected comparisons accumulate.

## Why the first mismatch works

For the proof only, denote by D(i) the ray distance of rank i.
The Rail path has one block per ray. At ray distance k it reads site
t−k at time t. The two phases separated by P · 2^i have their
rightmost difference at moving coordinate −D(i). Ordinary Rule 30
preserves that difference along its right-moving characteristic.
Consequently **every** comparison agrees at k < D(i) and disagrees
at k = D(i). This holds for every initial phase. See
[Seek.discrepancy, searching and found](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeek.lean).

The first reading in the successful block equals the genuine phase
selected by [Rail.Double](../retry_rail_double/README.md).
The [state identity](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekWord.lean)
shows that its arithmetic agrees with the single integer encoding.
The [block proof](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekRun.lean)
tracks all interim states and excludes extra reports.
The cost of removing the distance lookup is two reads on every visited
ray, including unsuccessful comparisons. The value D(i) appears only
in the proof and in optional validation against the older reader.

## Intervention and replay

The one-rule program appending 0 starts on input 1. Of the 36 holds
from 2 through 37, exactly six give a mismatch.

| Hold | Requested rank | Bits | Action |
| ---: | ---: | --- | --- |
| 16 | 1 | 01 | Store 0 |
| 24 | 2 | 01 | Report high |
| 27 | 4 | 10 | Store 1 |
| 29 | 5 | 01 | Report the generated low |
| 36 | 7 | 10 | Store 1 |
| 37 | 8 | 10 | Report empty |

At hold 37 the two readings occur at 2^117 + 15936 and
2^117 + 32320. Clearing the single emitted high at tick 15936,
site 15899 inverts **both** readings. The receiver still discovers
the same ray, keeps all previous observations unchanged and now
reports low. [Seek.inverted and Seek.low](../../../Rule30/DoubleRelayBobbinTrackRetryRailSeekEdit.lean)
prove this late-channel effect beyond the original input. A head
edit also flips the pending bit at its discovery. No assumption is
made about later synchronization after the edited command.

The Python harness checks exact returns of the entire retained
right-hand row before reducing long elapsed times. The tests disable
the existing distance lookup during discovery, independently evolve
the first two ordinary light cones, replay the single-site change,
and compare the complete decisions with the earlier calibrated reader.

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryRailSeekEdit
python3 -m research double_relay_bobbin_track_retry_rail_seek
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_retry_rail_seek.py'
```
