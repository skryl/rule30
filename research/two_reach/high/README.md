# Two retained threshold flags with feedback

`Rule30.TwoReachHigh` implements a second interface for
[paired Minsky instructions](../pair/README.md). Here sites 7 and 4
at every pair boundary carry the actual predicates X ≥ T and Y ≥ T.
The positive threshold T can be arbitrarily large. These bits are
operands for the next two-instruction transition.

For one six-label feedback loop a separate construction requires only
**three high commands** on a common rotation background. It works
forever with an effective finite input patch. A single edit to X can
prevent Y from falling. A separate edit to Y can suppress the later
X rise.

## How the stored bit controls a branch

At T = 2 the residual input on each counter has three values.

| Class | Possible value with flag low | Possible value with flag high |
|---|---:|---:|
| 0 | 0 | 2 |
| 1 | 1 | 3 |
| 2 | | 4 or higher |

The class alone never resolves 0 versus 2. On class 0 the actual
stored site decides the zero branch. For arbitrary T, class 0
contains 0 and T. `tests` proves the two zero tests. The threshold
flag itself is the nonzero test at T = 1.

The general compiler has five classes per counter. Above the
threshold they distinguish T, T+1 and at least T+2. Below the
threshold they distinguish 0, 1, the last two values before T and
the intervening range, giving priority to 0 and 1 when ranges
overlap. Each class is a constant-size formula of one operand's
bounds for any proposed displacement.

`correct` proves that the class and carried bit give an exact
representative or an interval where two instructions agree on
the branch choices, signed changes and final flags. The compiler
uses one guarded table per possible combination of two classes
and a starting label. All guards are evaluated on the physical
packet. The low and high sites choose the actual transition
within the matching table. `recurrence` and `raw` prove the
update and sampling geometry. `Grow.first_late` and
`Grow.second_late` exclude every eventual period on each site
separately for the growing transfer machine.

The general input is an infinite stock of endpoint formulas over
the original literals. Only the threshold flags persist. The
starting label and residual classes are recomputed at each pair.

## A finite input example

One ordinary two-counter program alternates these two operations,
each taking two machine instructions.

1. DEC X branches to INC X on positive, or DEC Y on zero.
2. DEC Y branches to INC Y on positive, or INC X on zero.

Start at X = 0 and Y = T+d. At the start of cycle k the counters
are `max(0,k+1-T-d)` and `max(0,T+d-k)`. The first operation
drains Y. Once Y is empty the second operation keeps growing X.
The `Feedback` theorems give the exact values, both raw flags and
the all-future effect of editing X.

The specialized `Sparse` construction prepares a unary position
20d and two fixed translates for each T. Its commands are high
exactly at the three indices

```
20d,  20d + 40(T−1) + 10,  20d + 40(T−1) + 15.
```

This schedule encodes the two opportunities for a flag change in
this particular loop. Those opportunities are prescribed by the
input. The result of a command depends on the arriving packet.
A high command followed by four low commands acts on the five
packets by `[2,3,1,0,4]`. Five low commands act as identity.
The ordinary packet starts at state 3, advances to 0 and then to
1. The edited packet 4 is fixed throughout at every group boundary.

* `Sparse.launch` reads the command directly at tick `39j`,
  site `−18j−1`. The three high commands are not three isolated
  edits of the initial row. Dense inversion can mix the initial
  bits. `Sparse.fits` and `size` give a finite patch of length
  linear in T+d with a common period-12,238 left tail and zero
  right tail.
* Pair n is read at tick `390n`, origin `−180n`.
  `Sparse.correspondence` and `common` identify both physical
  flags with the six-label machine and with the general compiler.
* Changing only site 7 at any pair n ≤ 2d sets both flags high
  forever, including after the two later high commands.
  `Sparse.single`, `retained` and `raw` certify the edit, full
  packet and entire remaining controller.
* In a separate comparison, edit only Y site 4 at pair
  `2d+4(T−1)+1`. The first command restores a legal packet.
  `Sparse.oneY`, `sustained` and `reversed` prove that every
  subsequent pair has X low and Y high. The ordinary orbit has
  X high and Y low there.

For T = 2 and d = 1, the ordinary flags start at (0,1), become
(0,0) at pair 3 and (1,0) at pair 8. The two edits can be
checked on the same initial row.

```python
from research.two_reach.high.two_reach_high import trace

assert trace(2, 1, 20)[-1] == (1, 0)
assert trace(2, 1, 20, edit_x=2)[-1] == (1, 1)
assert trace(2, 1, 20, edit_y=True)[-1] == (0, 1)
```

Run `python3 -m unittest discover -s tests -p test_two_reach_high.py -v`.
The raw light cones require `orbit_fast` and `preload_fast`.
The specialized example has two persistent flags and eventually
constant sampled values. It leaves open a reusable unbounded
store and stationary universal alarm.
