# Chronology of two independent counter programs

A single physical five-state packet records which of two two-counter
programs halted first. Both tables, entry labels and pairs of initial
operands may differ. A separate four-operation plan registers exact
coincidence. Import `Rule30.TwoReachRaceFive`, namespace
`Rule30.Two.Reach.Race`.

## Independent inputs

[A shape](../../../Rule30/TwoReachRaceSource.lean) fixes the number of labels,
entry label and an exclusive upper bound b on each initial operand.
For every h, the layout enumerates feasible symbolic paths ending
at the **first** halt at step h. Every path contributes a conditional
five-cycle, controlled by elementary tests of just one table and
operand pair. The compiler never steps either supplied program or
asks for its halting time.

[The clock](../../../Rule30/TwoReachRaceClock.lean) interleaves scripts for
the two shapes and adds five low slots per stage. Both the slot
count and literal addresses are independent of the two tables and
operand values. For each slot j the selected literal or constant
appears at site −18j−1 on tick 39j. The initial cells can mix
multiple literals through the tape inversion.

## Physical results

Start the [order plan](../../../Rule30/TwoReachRaceOrder.lean) at state 0.
A left event applies the cycle [1, 2, 3, 4, 0]. A right event
applies [2, 4, 1, 0, 3]. The two actions do not commute. If both
events occur at the same step, the left action comes first.

| State after stage h | Left through h | Right through h | Order |
| ---: | --- | --- | --- |
| 0 | pending | pending | unresolved |
| 1 | halted | pending | left first |
| 2 | pending | halted | right first |
| 3 | halted | halted | right strictly earlier |
| 4 | halted | halted | left earlier or tied |

At tick 39n for the n slots through h, read from site −18n.
Offsets 5 and 4 give left and right halting, 7 gives a left win
including ties, and 3 is low exactly when both halted. The
[coincidence plan](../../../Rule30/TwoReachRaceTie.lean) uses a commutator
and starts at 4. It switches to 0 exactly on the common first
halt, remaining there forever. Two nonhalting jobs do not match.

[All 32 predicates](../../../Rule30/TwoReachRaceTaps.lean) on the packet
are visible in one row. Before the five low closing slots set
j = n−5. At tick 39j + date(g), site −18j + site(g) reads the
bit of mask g indexed by the state after the stage. Each tap is
within eight sites of the moving controller and takes at most
29 ticks. The 160 checked prefixes allow arbitrary right exteriors.

## Time, support and the fixed alarm

[The time bound](../../../Rule30/TwoReachRaceBudget.lean) is
195(h+1) ≤ 39n ≤ 195(h+1) + 39 budget, with budget depending only
on the shapes and plan. This counts physical ticks. Constructing
the symbolic paths can cost much more. [Uniform support](../../../Rule30/TwoReachRaceSupport.lean)
proves existence of a common finite patch size for the full
infinite sequence of observations. In general a sufficient size
is **not known effectively**. Individual cells are computable.

For a given finite horizon, [Station.pass](../../../Rule30/TwoReachRaceStation.lean)
feeds the actual resulting packet to a further device. A ten-turn
map can select any predicate for a fixed 137-site detector.
`Station.pulse` proves the only possible hit is tick 13r+4,
r = 2049(3n+116). The row starts at −66r, has length 72r+8,
and has a period-two left tail and a blank right tail.

[Station.wins and Station.tie](../../../Rule30/TwoReachRaceFinal.lean)
need a complete horizon **only for the left job** to decide the
unbounded conditions. A strictly earlier right halt or a tie must
already be visible by that time. [Station.first_five](../../../Rule30/TwoReachRaceFive.lean)
uses explicit left cutoffs for one through five labels.

| Labels | Complete cutoff |
| ---: | ---: |
| 1 | 1 |
| 2 | b+1 |
| 3 | max(3b, b+3) |
| 4 | 40b |
| 5 | 5(6b+25)(b+5) + 5(6b+31) |

The second table may have any finite number of labels. Testing
both eventually halt, or constructing the full infinite row as
a finite patch, uses both cutoffs. These are theoretical bounds
and full enumeration becomes impractical quickly. This does not
give an effective universal halting compiler.

## Replay

```sh
lake build Rule30.TwoReachRaceFive
python3 -m unittest discover -s tests -p test_two_reach_race.py -v
```

[The replay](two_reach_race.py) uses the shorter independently
checked guard for the stationary detector, so its dates can
differ from the uniform bound. The following example runs one
uninterrupted cone per order.

```python
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_reach.race.two_reach_race import Job, trace

x = Job((I("decX", 0, 1), I("halt")), State(0, 1, 0), 2)
y = Job((I("decY", 0, 1), I("halt")), State(0, 0, 0), 2)
assert trace(x, y, 3) == (0, 2, 3, 3)
assert trace(y, x, 3) == (0, 1, 4, 4)
```
