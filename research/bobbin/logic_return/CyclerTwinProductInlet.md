# The three live Trio digits are optimal for common phase histories

The [affine controller](CyclerTwinProductDigit.md) uses a bank of
`U = 0013223` followed by a fixed word `V` of high residues. Initially
the rear cursor is zero. Can a different controller read a fourth
digit while returning the bank in the same format?

**At most three low digits can work**, for arbitrary controller size,
slopes and durations, under the common-history assumption below.
The existing compiler reaches exactly the digits 1, 3 and 4. Both
statements are proved in Lean for the five-rule source.

## Two runs suffice for the bound

For each low digit r separately, run the two banks with r and 5+r
copies of U. Require a nonempty common history of entering rear
phases, the same final rear phase and the following outputs.

| Starting bank | Result |
|---|---|
| U repeated r times | W |
| U repeated 5+r times | U repeated a times, then W |

Here a can be zero. W can include an arbitrary offset bank and a
new controller. Even equality of output profiles suffices. The
profile of a word is its next cursor and next high labels for a
sweep starting at zero. An equal profile permits respelling since
the next sweep agrees from any cursor. The entire history, duration,
final cursor, slope and W can differ between digits.

Split the second input immediately after its first five copies of U.
The rest equals the first input. Each word permutes the entering
phase histories, so the common exit forces the five copies to
preserve every phase of the history. Their descendants must have
the profile of a copies of U, by cancellation of the common suffix.
[Inlet.cancel](../../../Rule30/BobbinLogicReturnCyclerTwinProductInlet.lean)
proves both facts.

## The first few sweeps

The five copies begin at phase zero. The next phase x must be 2, 3
or 4. To see this, check the first three descendants of the block,
allowing arbitrary later phases. It cannot end after one or two
sweeps. For x equal to 0 or 1 it cannot end after three sweeps and
cannot preserve the phase on a fourth sweep either. The short-return
check covers every slope by looking at the first ten output labels
of two copies, with separate cases for zero and one copy.

Each copy of U advances the first cursor by 2. If d is the shift of
the fixed suffix V, then x equals 2r+d modulo five. Thus two of the
five digits are always unavailable. Supporting 1, 3 and 4 forces
d equal to 1. The [sharpness proof](../../../Rule30/BobbinLogicReturnCyclerTwinProductInletSharp.lean)
gives a common history for every quotient on each of the three
branches for any table and continuation.

## How small can a shared controller be?

An independent [native search](product_inlet.cpp) also excludes
every V whose first sweep emits **at most 16 high labels**, if all
three digits 1, 3 and 4 must work. This is a bound on the output
mass of V, with no bound on its initial length. There is no upper
limit on the duration of the proposed call.

* Follow five copies of U alone for 20 sweeps. Branch on all rear
  phases except the first, keeping each prefix while its output
  shift remains zero. Check for a terminal profile before pruning
  every step. There are no possible early returns, even with slope
  zero. There are 90,216 surviving phase histories. At length six
  they have 14, 16 and 9 distinct prefixes for digits 1, 3 and 4
  respectively.
* Write X for the first image of V from phase zero. In the first
  image of the whole bank its field is X shifted by 2r. For each
  six-phase prefix, the descendants of the first r copies of U
  determine the phases entering this field on sweeps two to five.
  The phases leaving it must be the rear phases on sweeps three
  to six. Split X into two halves. Propagate the first history
  forward through the left half, and the last history backward
  through the right half. Match the intermediate histories for
  all three digits, using the same halves each time.
* Replay every match on the quotient-zero banks, checking membership
  in the tree of 20-sweep histories. Also discard forced capture by
  phase 4. At phase 4 the alphabet 0, 1, 2, 4 reproduces only these
  letters, preserves phase 4 and never empties a nonempty word.
  If the quotient-zero bank enters that regime, all later phases
  are fixed. If the five-copy block also reaches that alphabet,
  its profile stays nonempty with shift zero and contains no 4.
  Zero copies have empty profile, one copy has shift 2 and two or
  more copies have a 4 in their profile. No future return is possible.

| Mass of X | Six-phase matches | Still possible |
|---:|---:|---:|
| 0 through 6 | 0 | 0 |
| 7 | 19 | 0 |
| 8 | 241 | 0 |
| 12 | 78,633 | 0 |
| 16 | 15,950,230 | 0 |

The bound through 16 is a native enumeration. The Lean capacity
theorem is independent of it. A controller with different phase
histories on adjacent quotients, a different representation or
a return inside a sweep can evade these tests. Regenerating the
controller indefinitely and realizing that process on a Rule 30
orbit remain open.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinProductInletSharp
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_product_inlet
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/product_inlet.cpp -o /tmp/inlet
/tmp/inlet 16
~~~
