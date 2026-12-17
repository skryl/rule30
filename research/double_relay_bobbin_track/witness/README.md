# Every generated head matters to a one-column listener

The [stationary locator](../locator/README.md)
can replace its external cyclic tag execution by the actual
[generated-head samples](../retry_sparse/README.md)
from the same single site. For the fixed eight-rule Script interpreter,
the listener gives exactly the positive ordinary ticks of the moving
singleton test. It can arm itself at the first high when recording starts
at any point during preparation.

The strengthened test has a causal property. Pick **any command i beyond
the entire original tape**. Flip site 0 at its first sample and let Rule
30 run without further interventions.

* The physical bit at the later moving read of command i flips.
* All original positive dates of command rank at most i still fire.
* **Every** original positive date of rank greater than i stops firing.
  Even arbitrary further corruption of the recorded samples cannot
  restore one of these later dates while that sample stays changed.

These claims compare the original dates. The edited trajectory might
report on other dates and need not encode a legal Queue. The listener
itself remains external. It uses unbounded integers and a calibrated
schedule, with growing storage. The result supplies neither a local
stationary Rule 30 receiver nor a finite-state observer.

## The test

For any proposed ordinary tick t since release, the low octal digits of
the strobe count t/P propose a rank n and an initial word u as in
[Locator](../locator/README.md). Require n divisible
by eight and the candidate length at most n. The only physical samples
after arming come from one fixed column at the two predetermined times

```
g + Diagonal.date p (3i+1)
g + Diagonal.date p (3i+2)
```

for 0 ≤ i ≤ n. Here g is zero on the original prepared board, or the
fixed header offset for an intrinsically armed installation. Even the
last of these dates is strictly less than t divided by one million on
every genuine report. Use the early pairs to authenticate u. Use the
same list to read each actual generated head in turn and advance the
two integer registers of the sparse reader, starting with nominal
elapsed time 0 and tail position 3·|u|. The candidate passes when

```
nominal after n observations = t
stamp(p,u) + t = 1 + P·8^n·9,586,983.
```

This works because the physical clock and the current tape v satisfy
`stamp(p,u) + nominal = 1 + P·8^n·(1+body(v))`. The body encoding is
injective. The constant on the right selects the exact singleton
10000000. A schedule alone could select counterfeit snapshots.
Here the measured clock authenticates the intervening commands.

## Why an altered bit cannot be repaired by the suffix

For command i, measure the nominal increment in units P·8^i. Its low
octal digit is 1 for a high, 3 for a low and 7 for empty. The contribution
from any appended payload is a multiple of eight whenever the tail
position is at least 3i+3. This holds on a live command. The tail
position never decreases, even for arbitrary later observations.
Every subsequent update is therefore a multiple of eight in these
same units.

Induction recovers every prior measured head from agreement of the
final clocks. At each command the two readers then share the clock
phase, so the raw **first** column bit must agree too. The second bit
can be immaterial on a high. This conclusion needs no assumption that
the second record was produced by a valid installation, or even by
Rule 30.

For i at or beyond the input length, the first sample date d precedes
the moving read at tick U. Both lie on the same right-moving ray. A
one-cell edit at (0,d) flips the physical bit at (U−d,U), because the
rightmost difference propagates east one site each tick. Taking i
strictly beyond the input length also preserves the full initial
authentication, including the end marker.

## Raw replay

```sh
lake build Rule30.DoubleRelayBobbinTrackWitness
python3 -m research double_relay_bobbin_track_witness
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_witness.py -v
```

The small physical replay uses the single appendant 1 and initial
word 1. Every command from rank 1 onward reads generated material.
The intervention at site 0 on tick 33 flips the moving read of
command 2 on tick 32,320 at site 32,287 from 0 to 1. Both stationary
records still authenticate the original word. The registers from the
raw sample pairs give these nominal opening ticks.

| Rank | Unedited | Edited |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 3,136 | 3,136 |
| 2 | 28,224 | 28,224 |
| 3 | 228,928 | 40,512 |
| 4 | 1,834,560 | 269,888 |

The raw run covers the actual moving read. The later clock numbers
come from the much earlier measured columns. Of all 256 possible
four-pair observations, 16 recover the original nominal at rank four.
All 16 agree at every first sample. The full eight-rule interpreter
is covered by the proofs. Its enormous positive histories are outside
this small replay.

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Witness`.

* [State](../../../Rule30/DoubleRelayBobbinTrackWitnessState.lean),
  [Schedule](../../../Rule30/DoubleRelayBobbinTrackWitnessSchedule.lean) and
  [Ring](../../../Rule30/DoubleRelayBobbinTrackWitnessRing.lean) prove
  `equivalent`, `before`, `only` and `precise`.
* [Digit](../../../Rule30/DoubleRelayBobbinTrackWitnessDigit.lean),
  [History](../../../Rule30/DoubleRelayBobbinTrackWitnessHistory.lean) and
  [Force](../../../Rule30/DoubleRelayBobbinTrackWitnessForce.lean) prove
  `remembered`, `history`, `aperture`, `force` and `suppress`.
* [Aperture](../../../Rule30/DoubleRelayBobbinTrackWitnessAperture.lean),
  [Flip](../../../Rule30/DoubleRelayBobbinTrackWitnessFlip.lean) and
  [Arm](../../../Rule30/DoubleRelayBobbinTrackWitnessArm.lean) prove
  `soon`, `reading`, `eastward`, `cutoff` and `armed`.
* [Witness](../../../Rule30/DoubleRelayBobbinTrackWitness.lean) proves
  `physical`, `Fixed.every`, `Fixed.intrinsic`, `Fixed.machine`,
  `Fixed.recurrent` and `Fixed.cut`.
