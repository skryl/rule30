# A third literal input and an independent fifth outcome

A single generated control can now reverse the final decision in
**all four ordinary input contexts**. The [earlier construction](../seven_revise/README.md)
had three such contexts. The new finite patch also takes a third
literal input z, which can select the fifth outcome without any
intervention.

Choose any Boolean function p(a,b) and an independent constant q.
There are 32 choices. For every N ≥ 24, the unedited Rule 30 row
computes

```
if z then q else p(a,b)
```

A positive answer first appears at **62+70N**. A negative answer
leaves the stationary detector silent forever. It tests sites 0 and
1 for 01 at every tick, including startup.

## Generated control

At tick **443**, the actual cell at site **15N−81** contains

* a XOR b when z is zero,
* the implication a → b when z is one.

For z zero, copy the row at tick 443, flip only this cell, then
resume Rule 30. The modified run now reports q for **every** a,b.
Choose program 16 to turn permanent silence into a report in all
four contexts. Program 15 reverses that experiment. Positive reports
still occur at 62+70N measured from the initial row. No other changes
are made between the flip and the stationary report.

The [fixed cyclic tag program](../seven_anchor/README.md) has the
same ordinary and diagnostic outcomes. Its corresponding active
instruction occurs after the original binary tape has been consumed.
It selects phase 143 for a zero and 158 for a one. In the source
diagnostic, substitute the other appendant [once](../seven_mirror/README.md),
then continue with the fixed program. The two possible appendants
are 3384 and 4230 bits long. A zero result on either source run
means the tape stays nonempty and unmarked forever.

## Initial cells and natural times

Write the low 22 bits of `0x353564`, least significant first, starting
at site 15N+1 of the period-15 wall. The three literal cells are

| Input | Site |
|---|---|
| a | 15N+5 |
| b | 15N+15 |
| z | 15N−168 |

No other initial cell depends on these inputs. With the original wall
on the left, all eight ordinary runs have distinct first report times.
Add 70N to every entry in this table.

| a | b | z = 0 | z = 1 | z = 0 with the tick-443 edit |
|---|---|---|---|---|
| 0 | 0 | 119 | 1281 | 392 |
| 0 | 1 | 56 | 434 | 1295 |
| 1 | 0 | 35 | 1134 | 378 |
| 1 | 1 | 63 | 756 | 392 |

The programmed installation replaces the left side by a finite
control word with an alternating exterior. At tick 18+70N, all
z-one and edited z-zero runs still have two undisturbed spatial
periods on the right of the station. Their first 28 positive cells
match the fifth read state. In the four ordinary z-zero runs, the
front has already supplied four distinct prefixes. The selected
44-tick control assigns an independent output to each prefix.
Program g uses bit a+2b for the four ordinary states and bit 4
for the fifth state. The left word has length 6 × (63+70N).

This is a restricted five-way decision. The z-one branch uses a
constant q. The proof that a one-cell flip forces q assumes z zero.
The cyclic tag table simulates supported Rule 30 rows.

## Verification

Import `Rule30.CompassBellApertureSevenQuintSource`. In
`Rule30.Watched.Control.Seven.Edge.Quint`, see `literal`, `natural`,
`distinct`, `control`, `revised`, `every` and `joint`. The results
about the edited snapshot count time starting at tick 443.

```sh
python3 -m research compass_bell_aperture_seven_quint 24
python3 -m research compass_bell_aperture_seven_quint 24 --gate 16
python3 -m research compass_bell_aperture_seven_quint 24 --gate 15
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_quint.py'
```

Replay checks each tick through the displayed last tick. The tests
exercise all 32 programs, all eight ordinary inputs and the four
diagnostics for each program. The Python function `source` constructs
the starting source clock and data. The full source run is too large
to enumerate. The Lean correspondence gives the unbounded results.
