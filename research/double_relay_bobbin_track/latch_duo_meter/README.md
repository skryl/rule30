# One raw observation per tick after any restart

On every armed [Flare](../../compass_queue/flare/README.md) orbit, a finite monitor
uses just one bit on every ordinary tick. It can start arbitrarily
late with no phase information. On a positive row it reports again
after every later cutoff. Every report is a fresh raw mismatch.
On a negative it stays silent forever. The sampled coordinate
alternates between two neighboring sites according to a fixed
eleven-step cycle.

## Monitor

Read site 7 for five consecutive ticks. On a quiet orbit the
five-bit word identifies a unique starting rotation of 01100100111.
If the word does not occur in that cycle, use starting rotation zero.
Advance the rotation five steps and repeat the following table
indefinitely. A mismatch against the second row gives a report.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Site | 6 | 7 | 7 | 6 | 6 | 7 | 6 | 6 | 7 | 7 | 7 |
| Expected | 1 | 1 | 1 | 0 | 1 | 1 | 0 | 1 | 1 | 1 | 1 |

The lookup needs only five startup bits and an eleven-state counter
during monitoring. There is no absolute date, supplied reference row
or second read at a tick.

## Proof

If site 7 is high, its next value is the complement of site 6. From
this implication, four consecutive matches in the table force both
sites 6 and 7 to be the predicted pair at the first of those ticks.
`Meter.determined` verifies that implication for every Rule 30 row,
without a Flare hypothesis. An infinite suffix of matches would
therefore make the pair periodic, which the westbound disturbance on
a positive [Echo](../../forward_loom/echo/README.md) row excludes.

`Meter.recurring` is the restart equivalence. `Meter.bound` gives a
finite deadline for the next report. Let L be the start of the first
double zero at site 2. From a monitoring tick s with L ≤ s+11, a
report occurs no later than s + floor((s+11−L+115)/2).
Before then the bound is L+9. The monitor does not need to know L.

`Meter.plain` and `Meter.blocked` apply the same result to the two
[Twin](../latch_duo_twin/README.md) contacts,
including the experiment where a single generated NAND is inhibited.
`Meter.Script.inspect` gives the corresponding quantified halting
equivalence. There are infinitely many reports on each positive
installation, while the installation still selects a finite pair of
command tests. The test uses a choice of two sites. A single fixed
column for all reports remains open.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoMeter
python3 -m research double_relay_bobbin_track_latch_duo_meter
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_duo_meter.py'
```

The two short beams first report on tick 1292. Flipping the generated
NAND at tick 6, site 651 suppresses the control forever and moves the
other first report to tick 1314. Opening the meter only at tick 5001
still produces reports on the latter row. The two-site meter and the
site-2 heartbeat have different first-report times.
