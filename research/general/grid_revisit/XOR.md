# Autonomous parity from adjacent cells

Every 1776 ticks, two adjacent Rule 30 cells hold the next operand X
and the complement of the running bit D. After 1123 ticks, one cell
386 sites west of X reports D XOR X. The next adjacent input pair
appears 612 sites west of the last pair. All operands are installed
before the first tick. No updates from outside the orbit are needed.

The same [stationary alarm](ALARM.md) works for every finite input word.
A diagnostic changing any one X cell at its moment of use flips the
answer, including whether the detector **ever** fires.

## An ordinary trace

Start at D=0 with input 1011. At every visit the other cell is one
site to the right of the listed X site.

| Tick | X site | X | NOT D | Output tick | Output site | D XOR X |
| ---: | ---: | -: | ---: | ---: | ---: | -: |
| 0 | 128352 | 1 | 1 | 1123 | 127966 | 1 |
| 1776 | 127740 | 0 | 0 | 2899 | 127354 | 1 |
| 3552 | 127128 | 1 | 0 | 4675 | 126742 | 0 |
| 5328 | 126516 | 1 | 1 | 6451 | 126130 | 1 |

The 193-cell detector at sites −194 through −2 fires once, at tick
857718. In a separate diagnostic, toggle site 127740 at tick 1776
after sampling. The four outputs become 1, 0, 1, 0 and the detector
stays silent forever. The other X cells and all their times and
positions stay the same.

## How the next operand arrives

The [front](../../../Rule30/GridRevisitPhaseXorFront.lean) occupies
893 cells. Give its westernmost site the coordinate j. Its operand
and state are at j+834 and j+835. The next front starts at j−612
after 1776 ticks. Call a right-moving line of sites i+t a ray with
initial address i.

The next state arrives at j+223, on the ray starting at j−1553.
Until that arrival the raw pair on this ray and its eastern neighbor
follows one common period-34 trace, independent of both incoming bits.
The [finite certificate](../../../Rule30/GridRevisitPhaseXorCheck.lean)
checks this through the last tick before the new pair. Both state
values produce the same lower 835 cells on the undisturbed front.

The [installer](../../../Rule30/GridRevisitPhaseXorLoad.lean) uses
that common drive to prepare the entire region west of the arriving
state. It inverts a 1776-tick strip once per input before launch. The
target includes the next X, its western context and all later input
cells in encoded form. Choosing an operand takes no knowledge of the
state it will meet. The initial western region depends on the input
suffix, and changing a later operand can change many initial cells.

The [orbit proof](../../../Rule30/GridRevisitPhaseXorOrbit.lean)
checks the recurrence and single-cell interventions for every split
of every finite input word. The exterior periods are two on the left
and one on the right. The [receiver proof](../../../Rule30/GridRevisitPhaseXorAlarm.lean)
sets the terminal deadline at 5836 + 1776n for a word of length n+1.
An empty input uses a single zero. The first contact is at the deadline
for a final one, and 34 ticks later for a final zero. The observer only
checks for one fixed word at one fixed location.

The live register has two logical states. The input may be arbitrarily
long but is prepared in advance. The next challenge is to let the
machine determine how many updates run before the alarm.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
lake build Rule30.GridRevisitPhaseXorOrbit
python -m research.general.grid_revisit.grid_revisit_phase_xor 1011
python -m research.general.grid_revisit.grid_revisit_phase_xor 1011 --flip 1
python -m research.general.grid_revisit.grid_revisit_phase_xor 101101001 --start 1 --short
python -m unittest discover -s tests/python/general -p test_grid_revisit_phase_xor.py
~~~

[The runner](grid_revisit_phase_xor.py) verifies every pair and
output on the actual input row. It samples the alarm at the possible
report tick and the two neighboring ticks. The all-time property comes
from Lean. The `--short` option omits the detector and stops at contact.
The `--lean` option regenerates the local certificate module.
