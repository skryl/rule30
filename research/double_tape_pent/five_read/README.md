# All five stationary outputs on one vertical column

Read the raw Rule 30 bits at **site −500**. A fixed test on the last
4,873 bits identifies the output of every pass of the
[Pent station](../overview/README.md). It works for **any sequence of
the 3,125 possible maps**, even when the program never repeats.

Every tick is tested, starting as soon as the window is full. The
test reports exactly one label at tick **6,566i + 6,069**, where i
starts at zero. That label arrives at the station 497 ticks later.
No phase counter, reset signal, station reading or instruction list
is supplied to the observer.

## The test

Let f(t) be the physical bit at tick t. The following procedure is
equivalent to five fixed predicates on a vertical window.

1. Compare f(t) with f(t − 101). Require a difference now and equality
   on each of the preceding 429 comparisons.
2. Read the five indicated bits in the order shown. If none is low,
   stay silent. Take the first low and check that the bit 101 ticks
   after it was high. On success report the label above that low.

| Label | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Ticks before t | 4,468 | 4,569 | 4,670 | 4,771 | 4,872 |
| Offset in a genuine pass | 1,601 | 1,500 | 1,399 | 1,298 | 1,197 |

On every other tick the detector stays silent. The entire rule is
implemented online by [events](double_tape_pent_five_read.py).
The detector has no access to the expected date of its next report.

## Where the five digits come from

* [Moving edge](../../../Rule30/DoubleTapePentFiveTrack.lean). Each output
  returns on a lane. Just before it passes the probe, one identifiable
  bit is low. Its date shifts by 101 for each unit of label. The
  background at those five positions would have been high. Within
  25 ticks of the selected low the background is restored through
  offset 6,068.
* [First change](../../../Rule30/DoubleTapePentFiveEdge.lean). At 6,069 the
  next instruction has just broken the 101-tick rhythm. Rule 30
  propagates a known boundary difference for 35 ticks to this probe.
* [Alignment](../../../Rule30/DoubleTapePentFiveDetector.lean). A proposed
  window starts at offset 1,197 if genuine. Too early, or too late
  in the previous pass, its final comparison would lie on uninterrupted
  background. Slightly late, it would include the earlier break in the
  429 comparisons required to match. At any remaining offset the
  proposed low and the bit 101 ticks later would agree. These cases
  exclude false starts even across two different commands.
* [Complete trace](../../../Rule30/DoubleTapePentFiveRun.lean). All five labels
  agree with the corresponding spatial [Flash](../flash/README.md)
  reports 4,951 ticks earlier. The argument also applies after a
  diagnostic edit that replaces a written packet by a valid alternative.

Only the [three proved properties](../../../Rule30/DoubleTapePentFiveView.lean)
of each pass enter the detector proof. All readings before the
selected low can be arbitrary. The four-reading [zero-only
test](../pulse/README.md) at −535 needs fewer comparisons
and finishes 35 ticks earlier.

## A live queue and its empty detector on the same site

For the [alternating relay](../../double_relay/port_alternate/README.md), retain
the original encoding. Labels 1 and 4 mean a zero digit. Labels 2
and 3 mean a one. Label 0 alone means an empty queue. On W = 00,
V = 1 and input 11, the first eleven reports give the following
heads. Each dash is an actual empty report.

| Experiment | Heads | First empty report |
|---|---|---:|
| Ordinary Rule 30 | 11001011001 | Never |
| Reverse −301 at tick 33,493 | 11001110010 | Never |
| Reverse −301 at tick 26,927 | 11000------ | 38,899 |

The two interventions are separate experiments. One reverses a
regenerated selector. The other changes the final high of the long
payload to a zero and suppresses regeneration. The
[all-time proof](../../../Rule30/DoubleRelayAlternateColumn.lean) covers both
for arbitrarily late eligible rounds. It recovers each letter of WV
and V in order. This still uses fixed templates and a finite register.

```sh
lake build Rule30.DoubleRelayAlternateColumn
make orbit_fast preload_fast
python3 -m research double_tape_pent_five_read
python3 -m unittest tests.python.double_tape_pent.test_double_tape_pent_five_read
```
