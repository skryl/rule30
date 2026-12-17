# A stationary alarm for all 512 nine-state predicates

After any finite [nine-state program](../nine/README.md), watch **physical
site 8** at every tick. Its first chronological **011101** reports that
the final label belongs to a selected subset. A rejected input never
reports. The same row also works with the simultaneous word **00100**
at sites 6 through 10.

The choice of subset is part of the installed program. All nine initial
pairs share the whole command region. Just four raw cells encode the two
input trits. Ordinary Rule 30 supplies the state changes, the decision,
and the signal to the stationary receiver.

## Example

```sh
python3 -m research two_nine_alarm
```

The single instruction `branch X` decrements a positive X, and increments
Y when X is zero. The selected predicate is that both outputs are zero.
Changing one initial X pin gives the following physical runs.

| Input | Output | Guarded decision at tick 884 | First spatial hit | First completed vertical word |
| --- | --- | --- | --- | --- |
| (0,0) | (0,1) | reject | never | never |
| (1,0) | (0,0) | accept | 198542 | 198551 |

Python scans each light cone through tick 198582. The Lean proof excludes
every later hit on rejected inputs.

## Constructing a decision

One 19-cell command takes 13 ticks. The [terminal command](../../../Rule30/TwoNineSense.lean)
places the negated answer at the new origin and a high guard immediately
east of it. The complete western continuation is preserved. There are
16 choices of command. Each independently chooses the answer for labels
0, 1 and 2, and a common answer for labels 3 through 8.

Prepending one of the four physical keys replaces the set of accepting
labels by its preimage under that key. The Python search builds reachable
sets by total turn count. After 21 preceding turns every subset is
available. The [checked table](../../../Rule30/TwoNineSenseBook.lean) uses 256
entries because complementary predicates share their keys. They differ
in one bit of the final command. `Nine.Sense.separate` verifies the
22-turn result for arbitrary unused material and every packet. No claim
of optimality is needed.

## Timing and inputs

For a device costing C turns, include three input turns and 22 decision
turns. The four input pins have offsets 2 and 5 for X and 7 and 4 for Y
from a common origin. The 101-cell western period and blank east are
independent of both program and data. The patch length is between
`331 N + 2126` and `331 N + 2226` cells.

```
N = 25 + C
T = 13 N
m = 20 + floor(T / 4)
D = T + 78 + 820 m
```

The guarded decision is ready at T. The [remote receiver](../../../Rule30/DoubleTapeRemoteBeatShort.lean)
first detects acceptance at D − 31 on the single column or D − 40 on
the five sites. The observer never needs these dates. The compiler
uses them to place the work area beyond the observer on the initial row.

[Alarm.program_first](../../../Rule30/TwoNineAlarmRun.lean) and
`Alarm.program_accepts` instantiate the result on any finite list
of the 26 oriented [two-trit instructions](../nine_pair/README.md). Here
`T = 325 + 559 n` for n instructions. `Alarm.both_zero` specializes
to the joint zero predicate. Each device emits one final decision and
the two live trits each remain bounded by two.

```sh
lake build Rule30.TwoNineAlarmRun
python3 -m unittest discover -s tests -p test_two_nine_alarm.py
```

The tests compare the installed selector table to its Lean certificate,
replay all 4608 packet decisions, and check uninterrupted physical orbits
with the repository's `orbit_fast` and `preload_fast` helpers.
