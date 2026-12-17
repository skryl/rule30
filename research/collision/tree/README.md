# Checking any two-counter program up to a chosen horizon

Fix an instruction table, an entry label and a horizon k. The compiler
can now lay out the program before either initial counter is known.
At launch, load copies of unary counter bits into the designated packet
slots. A single ordinary Rule 30 run executes the test.

Look for `0000100011100001` at sites 12 through 27 in increasing order.
The word appears exactly once if the machine halts by step k, including
at step zero. In all other cases it never appears. No run trace is
supplied. [Ranges.exact](../../../Rule30/CollisionTreeQuadratic.lean) verifies
every tick for every table, entry label, counter pair and horizon.

The layout depends on k. The equivalence with the
[eight-phase cyclic tag compiler](../../../Rule30/DoubleRelayBobbinTrackTwo.lean)
is that the compiled queue eventually empties **if and only if some
horizon's row alarms**. The horizon counts two-counter steps. An
unbounded simulation would need one row chosen before the run, with
no required guess of the halting time.

## How the branches become physical

The [literal tree](../../../Rule30/CollisionTree.lean) makes a leaf for every
possible sequence of exits through step k. It represents a counter by
a stack of high bits followed by zeros. An increment prepends a high.
The nonzero exit of a decrement reads a high then removes the top. The
zero exit reads a low and leaves the stack unchanged. Both exits are
laid out regardless of either starting counter.

Each leaf supplies the sequence of bits required for that path, with
low tests inverted. It adds a final high if the path is still running,
a low at halt. [Product gates](../polynomial/README.md) combine the
bits in sequence. Exactly one path's guards all succeed. Its final
product is 1 if the machine is still running. All other products are
0. A high product delays the arriving marker by 60 ticks. The cutoff
therefore admits only halting runs.

[Panel](../../../Rule30/CollisionTreePanel.lean) locates the running product at
a single physical site after each factor. A separate diagnostic sets
that site to a chosen value. The next packet reads the replacement,
producing the corresponding trit 110 sites farther west in 216 ticks.
The ordinary runs use no changes after tick zero.

## Keeping the size quadratic

The literal tree can repeat contradictory paths. The
[range planner](../../../Rule30/CollisionTreePlan.lean) splits a still-unknown
initial amount only when no known units remain. For each counter a
branch remembers three things.

* The number of units already taken from the initial supply is a lower
  bound on the original amount.
* A zero exit turns that bound into an exact value. No later test of
  this original supply needs to branch.
* Any extra units from increments along this path are known. Consume
  them before returning to the original supply.

The resulting leaves are rectangles in the plane of initial counter
pairs. The planner uses no counter values. Each rectangle has a
five-bit term with a lower and upper test for X, a lower and upper
test for Y, and the running bit. For a counter n the lower test
`n ≥ d` is the d-th unary bit, counting from one. It is a constant
high for d = 0. A finite upper test `n ≤ d` is the inverted next bit.
An absent upper bound gives a fixed high.

[Limit](../../../Rule30/CollisionTreeLimit.lean) proves at most k+1 possible
remaining ranges on each axis. Each rectangle uses 37 long packets.
For the fixed table and entry label the [bounds](../../../Rule30/CollisionTreeQuadratic.lean)
therefore hold uniformly in both counters.

| Resource | Upper bound |
| --- | ---: |
| Long packets | 37(k+1)² |
| Tick of any alarm | 192 + 46,361(k+1)² |
| Finite patch between periodic tails | 907 + 213,490(k+1)² sites |

These bounds cover the physical patch and ticks. Planning unrolls
the instruction table symbolically for k steps. There is no claim
of a runtime queue for the cyclic tag tape. The separate
[Barrington construction](../../two/barrington/README.md) allows the program
instructions themselves to be loaded as literals, with a layout
uniform over tables of the same size.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research collision_tree 2 1 0
python3 -m research collision_tree 2 1 1
python3 -m research collision_tree 2 1 0 --tree
python3 -m research collision_tree 64 0 0 --table 'dx 0 1,dy 1 2,halt' --size
COLLISION_TREE_FULL=1 python3 -m unittest discover -s tests -p test_collision_tree.py
lake build Rule30.CollisionTreeQuadratic
```

The default program tests X first. A successful decrement tests Y.
Only a zero at that second test halts. All rejected branches grow
X forever. With k = 2, the three range terms and their products are

| X,Y | X positive, Y positive | X positive, Y zero | X zero | Alarm |
| --- | --- | --- | --- | --- |
| 1,0 | `11011` → 0 | `11110` → 0 | `10111` → 0 | 139,176 |
| 1,1 | `11111` → 1 | `11100` → 0 | `10111` → 0 | none |

The two layouts have the same 111 packets and 640,933-site patch.
On the second input the last trit exits at tick 24,036, exactly 60
ticks later than on the first. The literal tree needs 76 packets for
this short example. The range limit matters as k increases.

Use `--table` for comma-separated instructions. Labels start at zero.
`ix j` and `iy j` increment and jump. For `dx a b` and `dy a b` the
nonzero exit a comes first, the zero exit b second. Use `halt`
for a terminal label. The `--size` option skips physical simulation.
The normal replay checks every register boundary and the first alarm
through 32 ticks past the deadline. The all-time result is in Lean.
