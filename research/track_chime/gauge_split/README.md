# Read the two marks immediately

[Gauge](../gauge/README.md) waits for a calibrated phase to
read two adjacent sites. A second version can **remove calibration
and the wait**. Sample the newest two marks of the selected station
at the instant it is armed. Their separation varies. The eastern
mark alone is the empty bit.

**The controller remains external.** It still finds moving marks,
selects commands and counts returns. A simplified comparison uses
no captured profile on zero commands or on commands with no write.
For an actual write from a queue of h symbols, the capture holds
at most max(0, 3h−5) bit values. That count excludes mark locations,
masks, a station cursor and finite control.

## What the two marks say

In order of discovery, number the marks from zero. Station i uses
marks 3i+1 and 3i. These are west and east respectively. The
initial two pairs of depths are (3,1) and (7,6).

| West | East | Operation |
| --- | --- | --- |
| 0 | 0 | One |
| 1 | 0 | Zero |
| Either | 1 | Stop |

For the calculation write F = 8ⁱ and N for the current queue's
octal code, with digits 3 for one and 5 for zero. The arm tick is
F(5+N). The raw bit on mark 3i at a multiple of F is the parity
of that multiple. Empty has N = 0. Every nonempty code is odd.
On nonempty commands, the western mark similarly gives the parity
after division by 2F. A one gives an even quotient and a zero gives
an odd quotient. Neither division is performed by the reader.

## Which values must be saved?

Let Q be all marks through 3i. A live arm has every bit of Q zero.
Thus the final 15 or 16 returns of Q require only a zero test.
A command with no write needs nothing more.

For a write, take P through the most recent station at the arm.
Ignore the first 3i+4 marks of P when saving their values. A one
with a remaining suffix arms at a multiple of 16F, so all these
marks are zero. A solitary one has fewer marks in P and they are
all zero as well. To recognize a return, test the ignored marks for
zero and the remaining marks against the captured bits. After the
count for the appendant, resume the ordinary Q zero test.

With rule 0 and input 1, the reader uses the following pairs.
None of these commands requires saving a profile.

| Tick | Western site | Eastern site | Raw pair |
| ---: | ---: | ---: | --- |
| 8 | 3 | 5 | 00 |
| 80 | 71 | 72 | 10 |
| 320 | 302 | 303 | 01 |

With rule 11 and input 11 the first four commands need 1, 4, 7
and 10 captured bits as the queue grows.

## Why the selected high still needs a reader

When station i is selected empty, the sample occurs at tick 5F.
The same relative eastern site is high then on **every** input.
More generally, the entire history strictly west of the moving
reference position is identical in reference-relative coordinates
for all inputs. Lean proves that no predicate of just that history
can distinguish even a single pair of inputs with opposite answers.
This includes arbitrary observations at arbitrarily many times.

The first-change trigger at the fixed origin is essential to this
protocol. It selects a different starting point on the common
sequence. The argument does not rule out absolute-coordinate
detectors, observations crossing the reference or other encodings.

## Verification

```sh
python -m research track_chime_gauge --split
python -m unittest discover -s tests -p test_track_chime_gauge.py
lake build Rule30.TrackChimeFrostFlightGaugeSplitResult
```

[Pair](../../../Rule30/TrackChimeFrostFlightGaugeSplitPair.lean) proves
the two raw bits. [Quiet](../../../Rule30/TrackChimeFrostFlightGaugeSplitQuiet.lean),
[Hits](../../../Rule30/TrackChimeFrostFlightGaugeSplitHits.lean) and
[Delay](../../../Rule30/TrackChimeFrostFlightGaugeSplitDelay.lean) prove
the reduced capture size, masked return and zero tests.
[Walk](../../../Rule30/TrackChimeFrostFlightGaugeSplitWalk.lean)
proves equality of the arm ticks with Gauge.
[Result](../../../Rule30/TrackChimeFrostFlightGaugeSplitResult.lean)
proves the unique selected report, halting equivalence and the
limitation on relative observations. The
[tests](../../../tests/python/track_chime/test_track_chime_gauge.py) include independent raw
light cones, scalar and accelerated comparisons, 45 direct
comparisons with calibrated contacts and repeated growth.
