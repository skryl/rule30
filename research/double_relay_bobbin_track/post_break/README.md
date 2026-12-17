# One breach gives a recurring alarm on periodic stock

The [Ferry register](../../watch_head_canal/ferry/README.md) supports an alarm with
one uniform background. Clearing one high at the right phase creates
a front moving three sites west every eleven ticks. A fixed literal
word appears as it passes a post. A second, four-cell test fires
arbitrarily late, long after the front has crossed the post. Neither
test needs a clock or a separate control near the post.

Three levels of the construction have different input requirements.

* **Autonomous flight.** On the two-sided periodic background, remove
  one remote high from the initial row. The travel time to a fixed
  post can be arbitrarily large. No later edits are needed.
* **Driven receiver.** Give one pin arbitrarily many clearing requests.
  All requests during low phases are ineffective. The first request
  during a high phase launches the front. The evolving receiver is
  never reset.
* **Five-appendant application.** An external conversion of
  [Penta head dates](../../penta/path/README.md) supplies these requests. The
  timing carries the head bit. Generating the requests autonomously
  from an unbounded computation remains open.

## The medium and the two tests

At site i the background is bit `(−2−i) mod 120` of the integer

```text
0xfed54093f9141e321fa8a47c3d75e4
```

using bit zero for the least significant bit. The whole background
moves left three cells after eleven ticks and returns after 440.
At site −1 it is high at time zero and low at time 220. Lowering
site −1 at time zero gives exactly the exceptional bit needed by
Ferry. In fact every initial site from zero eastward can be chosen
freely on the active branch. The quiet branch uses the original stock.

At a post i inspect these two tests every tick.

1. The horizontal word on sites i−11 through i−1 is **01111001000**.
   This is a literal `Rule30.Detector`. Lean checks absence throughout
   all 1,320 space and time phases of the stock. If the breach began at
   m−1 at the proper stock phase, it gives this word at i=m−3k after
   11k ticks.
2. Compare the adjacent sites i−1, i to the adjacent sites i−121, i−120.
   A difference in either bit is an alarm. This fixed Boolean predicate
   fires arbitrarily late on active runs and never on stock. The
   recurrence guarantee is for this comparison. No recurrence of the
   particular eleven-bit word is needed.

For an unmodified Rule 30 evolution, comparing the pair i−1, i with
itself 440 ticks later also suffices. In particular, remove the
initial high at 120k−1, leaving the same background for every k.
The literal word occurs at post zero at tick 440k. No individual
site i is affected while i+t < 120k−1.

## Why the receiver keeps reporting

A pair of columns agreeing for n+1 consecutive ticks determines n+2
equal cells in the starting rows, extending to the west. This follows
by solving Rule 30 for the left input, one cell at a time. Apply the
argument to the row and its translate by 120 sites.

At tick 11k, the first discrepancy is at a=m−3k−1. That site is
low and site a−120 is high. Once a<i, the two pairs at the post
must differ somewhere in the interval from 11k through 11k+i−1−a.
This gives arbitrarily late discrepancies without any subsequent
input. It works even if all sites at and east of the original input
pin can be overwritten after the first eleven ticks. Ferry protects
the moving edge, and the recovery argument uses only sites to the
west of the pin. There is no transition to a terminal control of
the kind analyzed in [Seam](../post_seam/README.md)
or a sequence of homogeneous [Courier](../post_pure/README.md)
launches.

## One fixed pin and the Penta application

The receiver accepts an arbitrary set of request times divisible
by 220. Each request forces site −1 low. Suppose the first request
divisible by 440 is at tick F. At post −60 the literal word is
then present at F+220, and the four-cell comparison fires arbitrarily
late. If there is no such request, the trajectory agrees with the
untouched periodic background at all times.

Let t be an original Penta head appointment and Q its public quantum.
A selected command supplies one request at

```text
440 t² + 220 (⌊(t−1)/Q⌋ + 1).
```

The dates are strictly ordered and each is later than its source
appointment. They are divisible by 440 exactly on high commands.
The [Pulse](../../penta/tempo/README.md) service may omit any set of reports so
long as some report remains after every cutoff. The literal detection
and the recurrent comparison each characterize CM2 termination **on
the externally driven receiver**. The quotient already exposes the
answer at every command. This timing conversion is the remaining
interface to replace, and it takes place outside Rule 30.

## Proofs and checks

All statements are under `Rule30.DoubleRelay.Bobbin.Track.Post.Breach`.

| Lean module | Main statements |
| --- | --- |
| [Break](../../../Rule30/DoubleRelayBobbinTrackPostBreak.lean) | `arrive`, `eleven`, `periodic`, `apart` |
| [Pair](../../../Rule30/DoubleRelayBobbinTrackPostBreakPair.lean) | `alarm`, `spatial`, `recurrent`, `late` |
| [Mark](../../../Rule30/DoubleRelayBobbinTrackPostBreakMark.lean) | `on_wall`, `ahead`, `quiet` |
| [Stream](../../../Rule30/DoubleRelayBobbinTrackPostBreakStream.lean) | `West.travels`, `West.recurrent`, `West.literal` |
| [Gate](../../../Rule30/DoubleRelayBobbinTrackPostBreakGate.lean) | `undisturbed`, `launched` |
| [Alarm](../../../Rule30/DoubleRelayBobbinTrackPostBreakAlarm.lean) | `automatic`, `deferred`, `crossed`, `literal`, `persistent` |
| [Pulse](../../../Rule30/DoubleRelayBobbinTrackPostBreakPulse.lean) | `waits`, `order`, `phases`, `hit`, `pulse` |

The [Python replay](double_relay_bobbin_track_post_break.py)
evolves the ordinary light cones directly. It also exposes the external
timing conversion separately. Five [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_post_break.py)
check the oscillator, finite seed delays, multiple request patterns,
arbitrary eastern overwrites and the phase conversion.

```sh
python3 -m research double_relay_bobbin_track_post_break
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_break.py
```

## Exact first detection

[Exact](../../../Rule30/DoubleRelayBobbinTrackPostBreakExact.lean) proves a
first-occurrence guarantee for the eleven-site literal detector.
For the autonomous seed the first match at post zero is **exactly
440k**, even when k is zero. For the driven receiver the first
match at any post k ≥ 4 hops away is **exactly F+11k**. This includes
F+220 for the Penta receiver. Arbitrary later matches are allowed.

Outside the last three hops, the full observation window agrees
with the stock by locality. For the final three hops, let r range
from 0 through 10 within each hop. The leftmost
`11 − max(0, r−3)` cells of the detector can be computed independently
of the eastern continuation. Each of these 33 partial words already
differs from the required prefix. The [focused checks](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_post_break_exact.py)
enumerate all remaining suffixes and replay first detection with fresh
eastern replacements after launch.

```sh
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_break_exact.py
```
