# A fixed alarm from the period-34 pulse

Watch the same [193 cells](../../../Rule30/HiddenTileRegisterPatch.lean)
at sites −194 through −2 on every tick. For an accepting program the
specified word appears exactly once. For a rejecting program it never
appears, even after the later pulse arrives. The observer needs neither
a clock nor the program length.

A [third construction](FOLD.md) repeatedly consumes fresh operands
and lets a live register decide the alarm after the last update.

The alarm decides a finite test. Its construction sets a deadline based
on the number of input slots. Universality would need an unbounded
computation controlling a halt witness without a preset time limit.

## What drives the alarm

One [slot](PHASE.md) contains a selector S and two alternatives Z and U.
Write P for the conjunction of all selected bits and k for the number
of true selections. An empty program has P true and k zero. Both
controllers use the same detector and exterior periods. The length n
determines the size of the finite patch.

| Controller | Deadline d | First pulse | Alarm condition |
| --- | ---: | ---: | --- |
| [Slots](../../../Rule30/GridRevisitPhaseAlarm.lean) | 8650n | d + 34(n−k) | P |
| [Live controller and slots](../../../Rule30/GridRevisitPhaseBridge.lean) | 4213 + 8650n | d + 34(n−k + E·F) | P AND NOT (E AND F) |

In the first version, independently encode equal-length words A and B.
For equality use S = A, Z = NOT B, U = B in each slot. For disjointness
use S = A, Z = 1, U = NOT B. Lean proves both equivalences for every
finite list of pairs.

In the second version, A, B, C and F are four additional input bits.
One physical site writes D = A OR B at tick 155 and E = D AND C at
tick 375. The [bridge](../../../Rule30/HiddenFollowPhaseBridge.lean)
uses the pulse and F to control a 34-tick delay before the program of
slots. The controller sits 5442 + 11472n sites east of the initial
receiver boundary.

The [intervention proof](../../../Rule30/GridRevisitPhaseInfluence.lean)
replaces just the tick-155 cell with an arbitrary bit. With every
other cell unchanged, the later report and the alarm obey the same
formulas with that replacement for D. No edits occur in the ordinary
computations. This proves the causal role of the first report. It
does not require a corresponding intervention at tick 375.

## Why later pulses cannot trigger the alarm

For a controller and length, the [western receiver](../../../Rule30/GridRevisitPhaseDock.lean)
is identical on all inputs. The left exterior alternates with ones at
even sites. The right exterior is blank. Until tick d the eastern
signal has a common effective boundary on a ray moving one site right
per tick. Two raw pairs are equivalent there if their first bits and
the ORs of their two bits agree. Rule 30 then updates the entire western
side identically.

Before launch, inverse evolution under that common boundary prepares a
[chain](../../../Rule30/HiddenTileTurnChain.lean) at tick d. The first
pulse can arrive exactly then, or at least 34 ticks later. At d its
site reads 0 for on-time arrival and 1 while waiting. The chain inverts
that bit and drives a [terminal alarm](../../../Rule30/HiddenTileTurnDock.lean).
After it takes the bit, the proof allows any subsequent behavior on the
eastern side.

Set m = floor((11(d+147)+49)/10). The initial receiver ends immediately
west of 10m+118−d. Its input site at tick d is 10m+118. The inverted bit
is at site 10m+59 after 78 more ticks. The sole possible alarm tick is
d+68m+158. For the live controller with no slots those dates are 4213,
4291 and 330771, and the earlier controller writes occur at site 49347.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
lake build Rule30.GridRevisitPhaseInfluence
python -m research.general.grid_revisit.grid_revisit_phase_alarm --source 0 0 1 1
python -m research.general.grid_revisit.grid_revisit_phase_alarm --source 0 0 1 1 --flip
python -m research.general.grid_revisit.grid_revisit_phase_alarm 0 0
python -m research.general.grid_revisit.grid_revisit_phase_alarm 0 1
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase*.py'
~~~

The first run reports 0 twice, inverts 0 and fires at tick 330771.
The diagnostic flips the first report after sampling it. The second
report becomes 1 and the alarm stays silent. For one equality slot the
only possible alarm tick is 667116.

The [runner](grid_revisit_phase_alarm.py) samples the controller, the
receiver and three ticks around the possible alarm. Add `--scan` to
compare the full word on every tick through one past that date. Large
inputs are expensive because the native replay evolves the whole light
cone. The all-time guarantee comes from the Lean proofs.
