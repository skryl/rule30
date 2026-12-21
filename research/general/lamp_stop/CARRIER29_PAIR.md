# One tally and a live low bit

An incoming tally can keep its full value while a second physical register
repeatedly controls increments. One literal sets that register. Later updates
consume identical, data-independent pieces of the period-29 background. A final
piece releases the tally to another command. All pieces are present before
launch.

A job contains a bit `b` and a nonnegative weight `r`. If the incoming tally
is `k`, the pair after update `i` is

```
(k + i*b, b)      0 ≤ i ≤ r
```

The tally is the number of extra 29-tick cycles before the first departure
from the clock. The bit is the choice of departure word. Its value is also
available as a single complemented cell on the first tick of that departure.
Both observations refer to the same untouched Rule 30 orbit. The logical
integer `2*k+b` therefore gains two per update when its low bit is set.
The bit is a new operand. Extracting the parity of an incoming unmarked
tally is a separate problem.

## Example

```sh
make orbit_fast
python -m research.general.lamp_stop.carrier29_pair 101 '1*3' '0*2' '1*1'
python -m research.general.lamp_stop.carrier29_pair 101 '1*3' '0*2' '1*1' --flip 0
```

The initial word has two ones. The unmodified run shows the following
pairs, each starting immediately after loading the control.

| Job | Physical register readings | Released tally |
| --- | --- | --- |
| 1 times 3 | (2,1), (3,1), (4,1), (5,1) | 5 |
| 0 times 2 | (5,0), (5,0), (5,0) | 5 |
| 1 times 1 | (5,1), (6,1) | 6 |

The optional intervention changes one generated cell 94 ticks after entry
to the first job. That cell changed from 0 to 1 in the preceding interval.
Overriding it to 0 cancels all three increments, leaving 3 after the final
job. Later job weights and bits, the old tally, and the arrival date of the
first loaded pair all stay fixed. The intervention diagnoses causal reuse.
The ordinary computation has no edits.

## Geometry

A ray numbered `n` passes through absolute site `t−n` at time `t`. The
incoming trit at that cut uses the two adjacent cells at sites `t+1−n` and
`t+2−n`. In increasing site order, `00` gives trit 0, `01` gives 1, and
`1*` gives 2. At each possible first-departure date the clock trit is 0.
The two loaded words begin with different nonzero trits.

| Operation | Physical width | Ticks | Departure word |
| --- | ---: | ---: | --- |
| Load 0 | 328 | 230 | `21212121212200` |
| Load 1 | 328 | 230 | `12202122121202020` |
| Use | 481 | 344 + 29b | Same loaded word |
| Release | 199 | 144 | `2121` |

The [ordinary count loader](CARRIER29_COUNTER.md) costs 715 rays per
initial bit. Each later job costs `527+481*r` rays. Slot placement and
clock phase use only the initial word length and the weights. Changing a bit
does not alter any other slot. The west exterior is blank and the east
exterior has period 35. Both time and space are linear in the initial word
length plus the number of jobs and the unary sum of the weights. The replay
checks possible dates on moving rays and reads full words. Its sampling work
is separate from physical execution.

## Lean landmarks

* [PairRun](../../../Rule30/LampStopCarrier29PairRun.lean) proves the open
  plate transitions, including the whole quiet interval and raw contact.
* [PairJobs](../../../Rule30/LampStopCarrier29PairJobs.lean) proves the
  repeated conditional update and arbitrary concatenation.
* [PairBoard](../../../Rule30/LampStopCarrier29PairBoard.lean) gives a single
  fixed-exterior row, the exact count after any prefix, and both signals
  at every use.
* [PairPinRoute](../../../Rule30/LampStopCarrier29PairPinRoute.lean) proves
  the one-cell intervention at any job, all affected updates, and continuation
  through all succeeding jobs.

This adds one reusable low bit beside an unbounded tally. It leaves open
a second unbounded live index, conditional transfer between such indices,
and a stationary halt signal for an autonomous computation of unknown duration.
