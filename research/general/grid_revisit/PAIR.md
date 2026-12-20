# Two adjacent raw cells control a fixed alarm

Change only the cells at sites 67884 and 67885. Keep every other cell,
including both periodic tails, identical. Rule 30 writes the material
implication X → Y at site 67500 after 1121 ticks. The [fixed detector](ALARM.md)
at sites −194 through −2 fires exactly once for three inputs and never
for the fourth.

| X | Y | Site 67500 at tick 1121 | Detector |
| -: | -: | -: | --- |
| 0 | 0 | 1 | Tick 453704 |
| 0 | 1 | 1 | Tick 453704 |
| 1 | 0 | 0 | Never |
| 1 | 1 | 1 | Tick 453704 |

[The input theorem](../../../Rule30/GridRevisitPhasePairAlarm.lean)
covers these four ordinary orbits, plus an optional tape of further OR
instructions and an independent final control F. For the table the tape
is empty and F is 1.

## Inside the moving register

Use the [ordinary OR chain](FOLD.md). At a zero operand, D is at site i
on tick T and the next register will be at i−612 at T+1776. On tick
T+655 an adjacent pair at i−228 and i−227 reads 1,D.

The [two-pin gate](../../../Rule30/GridRevisitPhasePairGate.lean)
accepts every joint setting X,Y at this point. The next register equals
NOT X OR Y, independent of D. The [diagnostic proof](../../../Rule30/GridRevisitPhasePairRun.lean)
tracks a replacement of just those two cells through the rest of the
program and into the alarm. The remaining OR instructions and F stay
in place. The natural pair 1,D passes D unchanged. Both inputs can
vary freely in the initial installation above. This diagnostic tests
the same freedom within a running tape.

The [certificate](../../../Rule30/GridRevisitPhasePairCheck.lean)
checks both incoming states and all four settings of X,Y. It tracks all
allowed six-bit eastern endings with arbitrary further continuation.
Depending on X,Y the pulse leaves in one of three states. Their phase
offsets compensate for the differences in arrival time so the register
returns at the same tick in every case.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
lake build Rule30.GridRevisitPhasePairRun
python -m research.general.grid_revisit.grid_revisit_phase_pair 00
python -m research.general.grid_revisit.grid_revisit_phase_pair 10
python -m research.general.grid_revisit.grid_revisit_phase_pair 00 --during ""
python -m research.general.grid_revisit.grid_revisit_phase_pair 10 --during 10 --bits 00 --short
python -m unittest discover -s tests/python/general -p test_grid_revisit_phase_pair.py
~~~

The [runner](grid_revisit_phase_pair.py) checks the two cells, next
register, contact bit and detector within one tick of its possible
report. With `--during` the chosen prefix precedes one hold and a
diagnostic assigns the inputs after reading the original pair. This
version starts the source with A=1, B=0 and C=1. With `--short` it
omits the receiver and stops at contact. Regenerate the Lean checking
module with `--lean`. The all-time guarantee comes from the proof.
