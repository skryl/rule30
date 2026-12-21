# One westbound clock realizes all four-input truth tables

Use **one layout of 119 sites** between two blank tails. Every site is
constant or copies one of the four inputs. For each of the 65,536 Boolean
functions on those bits there is a single physical cell and tick that
returns its value for every input. All these observations coexist on
the same unedited orbit for each input.

This is a finite lookup. The external reader needs to know which
function to read. There is no unbounded program or intrinsic stopping
event in this theorem.

## The experiment

In increasing site order, starting at site zero, write

```text
110A1AA0B1ABAC01CBAACB00000B00D0CC1BBCC0100B0BBAACB0D0ADAADB0CB001BDB10BDCBC0D10BDB10A00CCCCABD1C00ADDCAD0A1CBC0AC01BB1
```

Use the same value at each occurrence of a letter. Let k = A + 2B + 4C + 8D.
Truth table bit k gives the requested answer. For instance, parity has
table 0x6996. The parity read is site −551466 at tick 551872. After
another 16 ticks the same value is at site −551482.

For a general table the [formal result](../../../Rule30/ComplexityWestSync.lean)
gives i < 34861 and d < 16 independent of k. For every n ≥ 0 the
value is at site i − t at tick t = 551872 + d + 16n. The
[replay](west.py) finds such a pair by a table lookup.

## Why the clock works

Write xᵢ(t) for the cell at i − t. In this frame the update is

```text
xᵢ(t+1) = xᵢ₋₂(t) XOR (xᵢ₋₁(t) OR xᵢ(t)).
```

Only the current and lower columns matter. This makes a calculation on
columns 0 through 400 exact, even if the entire row to their east changes
at initialization. At tick 512 those columns have settled into a common
16-tick cycle. The input selects the following phase relative to input 0.

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Phase | 0 | 5 | 2 | 11 | 12 | 1 | 14 | 15 | 8 | 13 | 10 | 3 | 4 | 9 | 6 | 7 |

The [input proof](../../../Rule30/ComplexityWestSeed.lean) checks each
positive projection and packed entry in the Lean kernel. The [orbit
proof](../../../Rule30/ComplexityWestStart.lean) relates the packed
calculation to physical cells.

A high at i−1 forces the OR to one. The next value at i then depends
only on i−2. This erases any uncertainty at i in at most 16 ticks if
the previous two columns are already correct and i−1 has at least one
high per cycle. The [column proof](../../../Rule30/ComplexityWestColumn.lean)
checks that property at every required column. Induction across the
remaining 34,460 columns gives the conservative bound
512 + 16 × 34460 = 551872.

Each temporal word contributes up to 16 rotations. The [packed
certificate](../../../Rule30/ComplexityWestArchive.lean) and
[coverage proof](../../../Rule30/ComplexityWestLookup.lean) check that
the union contains all 16-bit words. Reordering phases by the permutation
above therefore supplies all truth tables in ordinary input order. The
kernel checks the recurrence and set coverage independently of Python.

## The unbounded part

[West](../../../Rule30/ComplexityWest.lean) also applies to any row with
a westernmost one. There are arbitrarily high pairs of levels at which
a later register undergoes controlled changes. [WestProgram](../../../Rule30/ComplexityWestProgram.lean)
selects a phase that realizes prescribed writes at any finite number of
successive levels. [WestEffect](../../../Rule30/ComplexityWestEffect.lean)
shows how a single diagnostic change reaches a later level arbitrarily
late. Those comparisons use separate runs to establish dependence.

The phase selection can take exponential time. There is no claim that
higher levels repeat the four-input table coverage at polynomial cost.
L-hardness for explicit prediction still needs a scalable construction.

## Reproduce

```sh
python -m research.general.complexity.west --table 0x6996
python -m research.general.complexity.west --full
RULE30_WEST=1 python -m unittest tests.python.general.test_complexity_west
LEAN_NUM_THREADS=1 lake build Rule30.ComplexityWestSync
```

The short replay checks all 16 inputs at entry. The full replay uses
the compiled orbit_fast runner for every column and all 16 phases at the
later bound. The tests also regenerate the complete packed Lean numeral
from the literal pattern, check the masks, and decode all 65,536 tables.
