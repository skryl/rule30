# Three independent taps and a real earlier append

`Rule30.WatchHeadCanalTripleEarly` collects the results under
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple`.
The family accepts every three-letter tape `abc`. For any length
`L = h+1`, phase zero carries `1` followed by L zeros, phase one
carries L zeros, and phase zero is marked. A one in the middle
position can therefore perform a nonempty write without enabling
the alarm.

## Physical input and output

Set D to the Queue body value of L zeros. It starts at 4 for
one zero and updates by `D ↦ 4+8D`. Use `n = 130D` and `p = 41n`.
The three input cells are exactly `x[p+62] = a`, `x[p+53] = b`,
`x[p+48] = c`. All other cells agree across the eight choices,
including the whole western medium. These are the physical
period-32 taps at addresses 1, 4 and 7. The sparse launch word
comes from the Flare three-tap search. The small spacer and
stationary detector use the period-13 Canal medium.

The alarm is the first occurrence of 01 at absolute sites 0 and
1 on any ordinary tick. `Triple.allInputs` proves equivalence to
the source mark and either the exact tick `180+129n` or permanent
silence. `whenFirst` and `whenLast` place this tick strictly inside
the first marked moving command. For the shortest table this gives

| Input | First enabled phase-zero command starts | First alarm |
| --- | ---: | ---: |
| 1bc | 0 | 67260 |
| 001 | 864 | 67260 |
| 011 | 65888 | 67260 |
| 000 or 010 | never | never |

The 010 and 011 histories enter the last command together after
a genuine length-L append. Its start time is `32(11+512D)`.
At separation `n = 13m`, the physical receiver at zero is armed
at tick four. It rejects `13+129m` contacts before the positive
request, and rejects forever on the other branch. These are requests
of the receiver, distinct from command visits.

## What controls the decision

This is an early classification of the input. It emits locally at
tick 180, before either late visit. On 010 and 011 the cell at
`p+48+t` contains the complement of c both at tick eight and at the
third command. Setting only this cell at tick eight switches the
answer in either direction. At the third command the same edit
has no effect. `contrast` proves this distinction and `immunity`
covers any one edited cell at or east of that ray from tick 75 to
receipt. These interventions are separate diagnostic runs.

The raw table is physically one followed by zeros. The two field
lengths and launch age belong to the moving Queue interpretation.
The number of earlier commands in this example is bounded even as
their duration grows. No general intrinsic command reader follows
from this result.

## Checks

Run `python -m research watch_head_canal_triple --diagnostic` for the
shortest table. This checks all eight ordinary histories and both
late-input branches with single-cell edits at ticks 8, 75 and 65888.
The script uses the ordinary orbit backend. Its finite observation
ends at the alarm deadline. Permanent silence uses the Lean
invariant. Run `python -m unittest discover -s tests -p 'test_watch_head_canal_triple.py'`
for a shorter driver with additional lengths and tap checks.
