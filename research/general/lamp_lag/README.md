# A written bit reaches the alarm after two identical register writes

On the [Quick clock](../lamp_loop/README.md), a low NAND result
makes the stationary detector at sites 0 through 2 display `000`.
The next instruction then waits an extra eight ticks. How far back can
one trace the effect of a single changed bit on this decision?

The [recurrence theorem](../../../Rule30/LampLagResult.lean) gives a
qualifying round in every 1,408 ordinary ticks, starting from any tick
of any ready orbit. At the end of that round a newly written bit affects
a low alarm **23 ticks later**. Restoring the old value of that bit
on a separate copy leaves two intervening register writes unchanged.
Both copies of the register are high at both writes on both orbits.
The difference first appears at the gate, then in the register and
finally in the date of the next instruction.

## A single comparison

Count time from the start of a qualifying preparatory round. The real
orbit follows Rule 30 throughout. The comparison orbit restores just
one site at tick 8 and then follows Rule 30 as well.

| Tick | Real orbit | Comparison orbit |
| ---: | --- | --- |
| 7 | High gate `001` | Same |
| 8 | Selected site has changed | Its earlier value is restored |
| 9 | Instruction starts | Same start |
| 15, 16 | High gate, then register `11` | Same gate and same register |
| 17 | Instruction starts | Same start |
| 23, 24 | High gate, then register `11` | Same gate and same register |
| 25 | Instruction starts | Same start |
| 31 | Low alarm `000` | High gate `001` |
| 32 | Register `00` | Register `11` |
| 33 | Recovery | Instruction starts |
| 41 | Next instruction starts | Already started at 33 |

The [delay theorem](../../../Rule30/LampLagRun.lean) compares both gate
patterns at **every tick** from 8 through 30. It compares the fixed
instruction pattern `00101010` on sites −6 through 1 at every tick
from 8 through 32. Other cells may differ earlier. The result
demonstrates information surviving outside the register. No switch,
comparison, stored history or proposed date is supplied to the real
orbit. The alarm is compulsory for this family. It does not decide
halting.

The empty payload, positive word 3, has such a preparatory round at
tick 32. Site 1 changes from zero at 39 to one at 40. The two high
writes are at 48 and 56. The alarm arrives at 63 and the next start
is at 73. Restoring the old zero at 40 would give a high gate at 63
and a start at 65.

## The changed bit and its history

The [selection rule](../../../Rule30/LampLagSelect.lean) uses the row
at tick 8. It chooses a site from 1 through 4. For sites 1, 3 and 4
the old value is the bit at that site at tick 7. For site 2 it is the
blank at tick 1. The [write proof](../../../Rule30/LampLagFresh.lean)
derives these facts from the preceding round. A seven-tick lookback
is necessary in general. For ready word 1072 both copies start low.
Only site 2 succeeds at tick 8, and site 2 has already been high since
tick 2. This sharp example uses the full ready domain.

Changing one register copy can temporarily put the comparison outside
the usual invariant. The [repair proof](../../../Rule30/LampLagRepair.lean)
shows that any row with either copy high preserves the wall clock and
restores readiness after one round. The [operational test](../../../Rule30/LampLagWatch.lean)
therefore characterizes a successful substitution by silence of the
original low alarm for ticks 8 through 31 inclusive.

## How much must the comparison inspect?

The alarm still reads just three sites. A separate experiment
identifying which of the four substitutions succeeds can use a tree
of depth seven. Its complete set of possible queries is sites 3 through
13. The [lower bound](../../../Rule30/LampLagSelectSites.lean) shows
that any fixed set of sites supporting such a rule needs at least
eleven sites, even with arbitrary positions. Sites 4 through 10 are
mandatory. At most one of 3, 11, 12, 13 and 14 may be omitted. All four
substitution sites are necessary among the four allowed choices.
These bounds apply to a rule that works on **all** eligible enabled
rows, including ones supplied directly at the start of a run.

The [parallel check](../../../Rule30/LampLagBoard.lean) packs all
524,288 assignments of sites 3 through 21 into the bits of natural
numbers. The two low sites are high. Beyond site 21 no initial cell
can affect the relevant five-site prefix after sixteen ticks. Of
these finite prefixes, 90,752 begin a short, short, long sequence.
One of the register copies suffices on 87,680. The chosen tree uses
sites 1, 2, 3 and 4 on 56,000, 27,264, 4,672 and 2,816 prefixes
respectively. These counts come from the Python replay. The Lean
kernel certifies the selection rule itself.

## Replay

From the repository root, run the following commands. The replay
finds a qualifying start using unedited gate observations, then runs
a separate comparison on the same initial row.

```sh
python -m research.general.lamp_lag.lamp_lag --exhaustive
python -m research.general.lamp_lag.lamp_lag --word 115 --from-tick 1
python -m research.general.lamp_lag.lamp_lag --word 1072
python -m unittest tests.python.general.test_lamp_lag -v
lake build Rule30.LampLagResult
```
