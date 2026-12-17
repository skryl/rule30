# An unbounded geometric input to the live probe

A marker at site 14 + 58176n represents an arbitrary natural number
n. One interval costs **64640 ordinary Rule 30 ticks**. In the frame
moving east at one cell per tick the marker moves 58176 cells closer
and the entire counter interface returns with value n−1. A neighboring
bit remains stored. At expiry a three-state controller reads the
complement of that bit and can issue two physical subtractions.

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance`.
Import `Rule30.DoubleTapeProbeDistanceAlarm`.

## A moving register

Put the 13-bit integer 3415 + 4096p at sites −2 through 10,
least significant bit first. To the right put the period-101
Compass stock shifted by sixteen sites. At site 14 + 58176n flip
a single stock bit from one to zero. The guard immediately east
is one. The proof allows every cell farther east to be arbitrary.
There is no restriction below site −2.

Let T = 64640i for any i ≤ n. The following physical readings all
belong to the same trajectory.

| Tick | Site | Value |
| ---: | ---: | --- |
| T | T+10 | p |
| T | T+14 | 1 if i<n |
| T | T+15 | 1 |
| T+11 | T+11 | p XOR [i=n] |

`Stored.tick` proves one full decrement. `Stored.advance` and
`Stored.read` cover all visits through zero. For the emitter, eleven
rays recover in 3232 ticks. Two applications of the triangular Rule 30
period-doubling argument restore the complete 13-bit word in 12928
ticks. Five of these periods coincide with 6464 ten-tick legs of
the eastbound marker. The marker moves right 6464 physical sites
while the emitter moves right 64640 sites. All lower rays agree
with the trajectory without the marker until the chosen visit.
The counter theorem ends at zero.

## Coupling to arithmetic and detection

Choose a visit m before preparing the lower material. This choice
can be made without knowing n. `Mounted.atTime` installs any
requested command tape for every n ≥ m. It uses an inverse under the
unmarked periodic tail. The trit at the visit is always 1, so the
[probe](../probe/README.md) itself reads the physical sample
p XOR [m=n]. This commands a [joint debit](../probe_machine/README.md)
of two arbitrary-width base-four registers X and Y.
`Mounted.arithmetic` includes the full trace and both written
amounts. `board.stream` enters the recurrent arithmetic controller
with the actual joint borrow.

For a separate terminal experiment, `unit.exact` uses the same
407-site detector `Three.bell 0` at every width and distance.
Write U = 64640m + 404 + T_X + T_Y, where T_X and T_Y are the
register durations. Let d be the maximum of 608 and
13 ceil(U/8) + 4. The only possible alarm tick is U + 8d + 404.
It fires exactly when p XOR [m=n] is true and X = Y = 0. The
guarded delay and terminal script exclude both early and late
matches, including the entire geometric wait.

`control.single` makes the test a one-site change of the entire
initial row. Keep a later marker for m+1. A switch b installs
an earlier one for m at detector-relative site 16 − 6464m + 8d.
The later marker is in the arbitrary continuation of the earlier
one. The two switch settings differ nowhere else.
`control.exact` and `control.eventually` give the alarm condition
(p XOR b) AND (X = 0) AND (Y = 0).

## Replay

```sh
lake build Rule30.DoubleTapeProbeDistanceAlarm
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_probe_distance.py
python3 -m research double_tape_probe_distance 2 0
python3 -m research double_tape_probe_distance 0 0 --switch 1 --first
python3 -m research double_tape_probe_distance 1 0 --switch 1 --first
```

The moving test reports the triples (stored bit, positive, sample).
The arithmetic replay reads both trit interfaces and the full register
writes. It checks the complete terminal word on its scheduled tick.
The optional `--first` scan checks when a necessary 64-site suffix
first appears through that date. The proof of absence at all other
ticks is in Lean.

In the last example the switch is at site 1025160. The two visits
read (0, 1, 0) and (0, 0, 1). Both registers wrap from 0 to 63.
The detector matches at tick 1111362, also the first occurrence
of its checked suffix.

This implements unbounded decrement on a moving representation and
a live choice at any selected visit. The time of transfer is supplied
by the lower tape. Returning both updated magnitudes to growing
geometric storage and selecting the transfer time from live state
remain open.
