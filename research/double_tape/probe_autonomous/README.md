# One moving program for every geometric decrement

A single finite command now runs at **every opening through zero**.
The initial amount n only determines the location of a single eastern
marker. There is no table of zero dates and no observation number
selected during preparation.

The Lean import is `Rule30.DoubleTapeProbeAutonomous` in
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance`.

## Physical program

Choose registers X and Y as in the
[joint debit](../probe_machine/README.md), with widths kX+1 and
kY+1 in base four. The program width W is 404 plus both debit
durations. Prepare the row as follows.

* Below −2−W put zeros. Place one W-cell program at −2−W through −3.
* Put the [moving emitter](../probe_distance/README.md) at −2 through
  10 with bit p in cell 10.
* Continue with shifted period-101 stock. Clear the stock cell at
  14 + 58176 · 2^W · n.

For every i ≤ n put T = 64640 · 2^W · i. At that tick the whole
program has moved east by T and returned to its original bits. The
marker has closed one distance unit per visit. On the same trajectory
`disk.every` proves the following readings.

| Tick | Site | Reading |
| --- | --- | --- |
| T + 11 | T + 11 | q = p XOR [i=n] |
| T + 404 | trit at T | 1 + q |
| T + 404 + X duration − 612 | T + 78 | X borrow, q AND [X=0] |
| T + W − 612 | T + 78 | joint borrow, q AND [X=Y=0] |
| T + W | T − 2 | complement of the joint borrow |

Both physical writes are included. With A = 4^(kX+3),
B = 4^(kY+3) and joint borrow b, the written amounts satisfy

```text
X' + A Y' + q = X + A Y + A B b.
```

Thus p = 0 selects subtraction at zero and p = 1 selects it while
positive. Changing p changes only the original site 10. The program
is the same on both runs. The final cell tests are
`disk.onlyZero` and `disk.positive`.

## Why it repeats

`Ready.restored` and `Ready.advance` combine the marker flight with
the triangular return lemma. Over the unmarked periodic eastern
material, adding W arbitrary lower cells increases a sufficient
return time by a factor of 2^W. Until the marker arrives, the entire
program follows this unmarked evolution. `time.space` proves the
visits cannot overlap.

Each trit debit was proved for a specified infinite lower continuation.
`Above.debit` and `Above.pair` show that the actual finite prefix
suffices, preserving every packet, trigger, opening and closing digit
claim in the trace. This is essential because farther lower cells need
not return at these visits.

## Scope and replay

The cost is enormous. Even the smallest pair uses W = 14710, so the
proven visit gap is 64640 · 2^14710 ticks. `restored` directly checks
the full intervening dynamics for short lower words. `local` replays
the full arithmetic cone on each of the positive and zero inputs. It
omits the marker when the first affected cell is outside that cone.
The proof covers recurrence at the full width.

```sh
lake build Rule30.DoubleTapeProbeAutonomous
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_probe_autonomous.py
python3 -m research double_tape_probe_autonomous 0 0 0 --word 10
```

The geometric register carries its updated value forward. The two
arithmetic registers start fresh at each visit. No claim is made that
their new digits persist to the next visit. The detector moves with
the opening and is read at the stated dates. A stationary detector
for the unbounded succession, continuation after zero, and feedback
into a growing distance remain open.
