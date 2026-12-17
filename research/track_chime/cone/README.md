# When the second clock leaves the first clock's light cone

Two losses of an eleven-tick rhythm distinguish **zero, one and an
empty queue** on one ordinary Rule 30 orbit. An empty queue is the
only case in which the second loss is too far away for a signal from
the first loss to reach it in time.

This works with every binary cyclic tag table, including the
[fixed universal five-rule source](../../penta/overview/README.md). For that source, finding
even one such spacelike pair is equivalent to halting of the encoded
two-counter machine. All later commands have the same signature.

**The pairs are selected by an external observer.** It chooses new
columns and dates, measures the two waits and uses the comparison
to compute the next appointment. No fixed Rule 30 alarm has been
proved to recognize the transition. Rule 30 universality remains open.

## What changes in the actual cells

The two columns listen from times A and B at sites A−1 and B−1.
Each checks the same [six-bit vertical test](../short/README.md)
for the first departure from a copy of the Flare clock. Both departures
are guaranteed. Call their ages a and b, measured from the two
different start times.

| Queue | Ages | Position of second event relative to first | Effect of flipping the first endpoint |
| --- | --- | --- | --- |
| Zero at head | a < b | Inside the forward light cone | Second report comes earlier |
| One at head | a = b | On the eastward light ray | Second report is delayed or absent through the observation window |
| Empty | a > b | Outside the forward light cone | Second report is unchanged |

The space between events is B−A. The elapsed time is B−A+b−a.
Both the positions and times increase. The final column describes
a separate diagnostic trajectory. It flips exactly the last sample
of the first forbidden word, at the first station's measured loss.
The real reader uses no edits.

## One row for the whole computation

For every site i below zero use Flare bit 18+i. Put `00001101` at
sites 0 through 7. Starting at site 8 write `10`, the binary input,
the actual cyclic table header and a final one. All remaining eastern
cells are zero. The original clock at −1 stays shielded. The losses
are on translated copies farther east.

Let p be the dyadic source period. The external algorithm keeps
Walker's elapsed and write-extent registers. At command i it calculates

```
Q = p × 2^(3i+13)
T = p × (elapsed + 3 × 8^i) × 4096 + 70Q
A = T + 80rQ
B = T + 80sQ + 18Q
```

The retry numbers r and s may both be zero. They may also grow by
any finite amount before either station. Keep the cumulative
number across commands. Both probes finish before the next command.
The observer never computes a tap or searches a reference orbit.

To see why the comparison works, write u for the current queue and
use the usual [three-bit packing](../../../Rule30/CompassQueueBody.lean).
The proof derives T/Q = body(u)/2 + 72. It does not give u to
the observer. At a high this integer is odd. At a low it is
2 modulo 8. On empty it is 72. The extra factors of two at the
different appointments determine how deep the first changing ray
lies and thus how long the detector waits.

| Queue | Additional dyadic levels at A | Additional levels at B |
| --- | ---: | ---: |
| Zero | 1 | 2 |
| One | 0 | 0 |
| Empty | 3 | 1 |

A deeper ray always takes longer. Every visit includes at least
five correct raw samples before the first change. Both losses occur
before age 9Q. The same observer continues after exhaustion, so
arbitrarily late serviced commands suffice for the halt verdict.
The waits can be unbounded across commands.

## Exact native replay

```sh
python -m research track_chime_cone --count 3
python -m unittest discover -s tests -p test_track_chime_cone.py
```

The [native runner](../../../native/track_chime_cone.cpp) follows 128 exact moving
rays, with the east exterior zero. Every retained update depends only
on that ray and two rays farther east. The runner advances every
ordinary tick, with no reduction of elapsed time by periods. The
AVX-512 path uses eight lanes for four source rows and four diagnostic
copies. A scalar and an AVX2 path are also available.

Here are the three commands of the one-rule source that appends
`0` on a high, starting with `1`. It consumes the input, reads its
own generated zero and then has no data.

| Command | First epoch | Second epoch | a | b | Edited b | Decoded |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 157,286,400 | 195,035,136 | 38 | 38 | 39 | One |
| 1 | 1,241,513,984 | 1,543,503,872 | 47 | 51 | 47 | Zero |
| 2 | 9,663,676,416 | 12,079,595,520 | 59 | 55 | 55 | Empty |

Changing the appendant to `1` gives three consecutive ones.
Starting with `0` gives zero, empty, empty for either appendant.
All four examples use the exact appointment equations and literal
headers. The universal source is far larger and is covered by Lean.

## Lean proof map

* [Board](../../../Rule30/TrackChimeConeBoard.lean) installs the actual
  program header and proves the moving-clock bounds.
* [Loss](../../../Rule30/TrackChimeConeLoss.lean) and
  [Table](../../../Rule30/TrackChimeConeTable.lean) prove the six-bit signal
  and all three outcomes, including repeated visits.
* [Walk](../../../Rule30/TrackChimeConeWalk.lean) and
  [Time](../../../Rule30/TrackChimeConeTime.lean) establish the online algorithm
  and chronological order.
* [Result](../../../Rule30/TrackChimeConeResult.lean) gives
  `Cone.outcome`, `Cone.universal`, `Cone.forever` and `Cone.skipped`.
  These include arbitrary finite omissions of both kinds of station.
* [Edit](../../../Rule30/TrackChimeConeEdit.lean) proves the intervention table.
