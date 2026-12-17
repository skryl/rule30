# How much memory fits behind a timing gate?

A passing Rule 30 signal can store a number in its delay. The
[receiving gates](../grid_delay/README.md) use a waiting pattern that
repeats every 68 ticks to read the low bit of a delay measured in
units of 34. Can we put another gate behind the first, then another,
and keep the same timing?

There are two results with different kinds of evidence.

* **Lean proves exact limits for the arithmetic gates.** For one
  full-adder input, even one more cell is impossible on the 68-tick
  clock. Different input settings give different limits.
* **An exhaustive graph search covers all widths at 68 ticks** for
  the same incoming clock. Suppose the waiting pattern extends
  indefinitely. Once the first ray needs the doubled period, its
  two possible initial values each force every remaining cell. There
  are no more places to make independent choices.

Both restrictions concern a *waiting* pattern. The results allow
other periods, other incoming pairs, departures during the wait,
and computation in the wake of the pulse.

## Exact arithmetic limits

Ray j is ordinary site j+t on row t. Number the new rays 1, 2, …
from the incoming pair toward the west. In the table, the receiver
occupies the first 5, 6 or 9 rays. An extra ray counts only if **all**
the rays, including the receiver, return to their initial bits at
the stated tick. The input is the period-34 pair at phase 17 used
by the [weighted pulse](../../forward_loom/weave/README.md).

| Receiver | Initial bits as an integer | Return tick | Maximum extra rays |
| --- | --- | ---: | ---: |
| Half adder, 0 | 36 | 68 | 66 |
| Half adder, 1 | 39 | 68 | 4 |
| Full adder, 00 | 291 | 68 | 63 |
| Full adder, 10 | 289 | 68 | 21 |
| Full adder, 01 | 295 | 68 | 0 |
| Full adder, 11 | 293 | 68 | 7 |
| Controlled increment, any input | 24 through 27 | 136 | 1 |
| Same | 24 through 27 | 272 | 2 |
| Same | 24 through 27 | 544 | 4 |
| Same | 24 through 27 | 1,088 | 21 |

The westernmost bit has weight one. For example, the half adder
on input 1 has initial integer 39. A six-ray receiver plus four
more rays can repeat at tick 68. No choice of five extra rays works,
even if their initialization may depend on the input.

[ClockPassage](../../../Rule30/ClockPassage.lean) proves the test in
both directions. For every physical incoming trace, `realize` builds
a row with a successful extension while preserving all cells on
the incoming side. Conversely, `fits_of_return` reduces every actual
return to a path of test successes.
[ClockArithmetic](../../../Rule30/ClockArithmetic.lean) checks the
maxima and the failures one ray beyond them in the Lean kernel.

## Following all possible rows

Pack a temporal column into an integer with bit t for its value at
time t. Call the two known columns A and B, with A closer to the new
ray. If C is the new column, Rule 30 in moving coordinates gives

~~~text
C(t+1) = C(t) XOR (A(t) OR B(t)).
~~~

Only C(0) is free. The column returns exactly when A OR B has even
parity. If so, the two choices for C are complementary. Continue with
the pair (C,A). This is a finite graph for each fixed period.

Simultaneous time rotation commutes with the update. The program
chooses the least rotation of a pair, keeping a separate flag for
whether any ray so far has differed between t and t+34. It retains
**both** choices of C(0) as separate edges even when the same rotated
pair represents their destinations. Hash collisions are checked
against the complete pair and flag.

The search discards states that cannot take a further step. It then
repeatedly deletes vertices with no remaining exit. A surviving
vertex admits an infinite path because it has a surviving successor.
Conversely, no vertex on an infinite path can disappear at a finite
deletion step. Every path lifts back to physical columns by undoing
the simultaneous rotation at each step.

Two runs use different state descriptions. The smaller one stores
A and A OR B. This suffices because the next pair is C and C OR A.
The other keeps both raw columns.

| State | Visited | Survive | Survive after doubling | Two surviving choices after doubling |
| --- | ---: | ---: | ---: | ---: |
| A, A OR B | 61,328,273 | 7,313 | 6,417 | 0 |
| A, B | 61,340,912 | 7,322 | 6,420 | 0 |

There are three ways to enter the doubled part, up to rotation.
The prelude may be longer than its shortest possible length. After
doubling, two routes reach the same cycle at different positions.
The third leads to the alternating background.

| Shortest first doubled ray | Additional rays to a repeating effective pair | Cycle width | Clock shift per cycle |
| ---: | ---: | ---: | ---: |
| 83 | 1,045 | 1,475 | 35 |
| 122 | 3,733 | 1,475 | 35 |
| 229 | 163 | 1 | 1 |

The raw pair enters its cycle one ray later in each case. The
longer cycle's shift is coprime to 68, so 68 copies give a spatial
period of 100,300 sites. None of these paths returns to the original
programmable period-34 clock.

The [three example paths](paths.txt) record the first doubled ray,
the ray where the effective pair enters its cycle, the cycle width,
and the initial strip in hexadecimal at incoming phase zero. The
[replay](clock_passage.py) evolves each strip for all 68 rows and
checks the joining pair at every phase. This verifies the examples
separately from the enumeration.

## Reproduce the results

~~~sh
python3 -m research clock_passage --check
python3 -m unittest tests.python.general.test_clock_passage
lake build Rule30.ClockArithmetic
~~~

The optional complete search compiles [the graph enumerator](continuations.cpp)
with a C++17 compiler supporting 128-bit integers. It uses several GiB
of memory. Python checks each retained edge, recomputes all entry
distances, and follows the deterministic paths into their cycles.
The completeness of the enumeration depends on the C++ search.
It is separate from the Lean proofs of the arithmetic limits.

~~~sh
CLOCK_PASSAGE_FULL=1 python3 -m unittest tests.python.general.test_clock_passage
~~~
