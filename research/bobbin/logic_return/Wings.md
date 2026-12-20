# Two regenerated writers and a read of their new data

Four fixed words of the five-appendant cyclic-tag source write new
register cells, recover their original forms, then use those cells on
the next pass. After any chosen number of passes a single readout
combines both updated register values. A full 25-entry table can write
a bit to the running queue. On a two-address promise the updated values
can instead select and launch either of two arbitrary binary programs.

**The writers recur. Their outside clock still has a programmed
duration.** A native search below rules out returning that clock
unchanged in six sweeps. A different clock, a changing sequence of
clock words or another layout could still work.

## One write

The [four controller words A, B, C and D](../../../Rule30/BobbinLogicReturnWings.lean)
have 301 highs altogether. Digits here are absolute high positions
modulo five. Define the two halves

```text
X(m) = A 1^m B                  Y(n) = C 2^n D
```

A history gives the entering write cursor on each sweep at the left of
a block of highs. Its exit history gives the cursor seen by the next
block. In three sweeps the two forms [exchange roles](../../../Rule30/BobbinLogicReturnWingsHalf.lean).

| Enter | Input | Exit | Output |
|---|---|---|---|
| 122 | X(m) | 420 | Y(m+3) |
| 420 | Y(n) | 122 | X(n) |

In particular B writes three twos alongside the old cells and becomes D.
Three sweeps later D is B again and the freshly written twos become
ones. The six-sweep cycle is

```text
X(m)     Y(n)
Y(m+3)   X(n)
X(m+3)   Y(n+3)
```

The entering history is H = 122420 and the exit is H too. The exact
block relation holds for any number of repetitions of H and arbitrary
finite counts. The block contains no copies of B or D reserved for
later periods.

## The right clock and the read

On the actual FIFO the exit of one complete row determines the next
row's entrance. A right clock therefore has to turn H into 224201, its
one-place rotation. [Clock](../../../Rule30/BobbinLogicReturnWingsClock.lean)
gives a finite clock for any chosen number of periods, and the precise
sufficient condition for running indefinitely.

The [combined program](../../../Rule30/BobbinLogicReturnWingsProgram.lean)
uses one right clock for k periods, a final half exchange and release.
The clock depends on k and the Boolean table. The input counts m and n
are independent. At release the two registers hold

```text
x = m + 3k + 3                 y = n + 3k
```

The [readout](../../../Rule30/BobbinLogicReturnWingsTap.lean) changes
the entering phase to 1. The register cells become twos and threes.
The threes erase while advancing the cursor by y. The twos first become
threes, then erase, advancing it by x. The resulting two phase
coordinates are

```text
a = y + 1                             modulo five
q = x + 3 + [y modulo five ≥ 2]       modulo five
```

They distinguish all 25 pairs of low digits. The [sensor](Sensor.md)
turns them into an ordinary binary bit. Lean's Wings.Tap.bit proves
that after 6k+8 sweeps this bit is f(x modulo 5, y modulo 5) for every
Boolean table f. No step inspects these counts externally to choose a
command. The read consumes both registers.

For k = 3, m = 1 and n = 4 both counts reach 13. The sample table tests
whether their last digits add with carry in base five. After 26 sweeps
and 2,284,930 commands the final appendant is 00100. Its third bit
records the carry from 3 + 3.

## Executing a selected program

The [two-way branch](../../../Rule30/BobbinLogicReturnWingsChoice.lean)
accepts two addresses, with unrestricted high digits. The program
contains both continuations, compiled before either count is known.

| x mod 5 | y mod 5 | First five read phases | Program selected |
|---:|---:|---|---|
| 3 | 0 | 11134 | false |
| 1 | 3 | 40101 | true |

The two histories select [different packets](../../../Rule30/BobbinLogicReturnWingsSelect.lean).
Each packet contributes one high at any requested residue on its own
branch and nothing on the other. A selected continuation first
[clears the old registers and controllers](../../../Rule30/BobbinLogicReturnWingsClear.lean).
Blocks of five counter units disappear without changing any later
phase. The entire handoff takes 33 sweeps from the read entrance,
regardless of counter sizes or target lengths.

After 6k + 38 sweeps the binary queue and command phase exactly match
the selected program after its first sweep. Lean proves that they agree
at every command thereafter, and that source exhaustion occurs exactly
when that program exhausts. This is an internal branch on the same
source orbit. No branch decision is supplied from outside.

For the default targets, the false branch empties and the true branch
repeats `10000` forever. These examples replay every appendant, sharing
equal binary substrings to keep the computation small.

| k | m | n | x | y | Commands through handoff | Remaining queue |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 0 | 0 | 3 | 0 | 77,303,025 | empty |
| 1 | 0 | 0 | 6 | 3 | 163,629,635 | 10000 |
| 1 | 2 | 2 | 8 | 5 | 163,940,560 | empty |

One period of writing changes the outcome from zero initial counts.
The last two examples use the identical clock and program. At every
fixed k there are initial counts for either address. The other 23
addresses have no dispatch guarantee. This read consumes both
registers, and an indefinitely replenished clock remains open.

## Can the outside clock also return unchanged?

[The C++ search](wings_clock.cpp) exhausts every finite word W with
six-sweep action from H to 224201 and output W. **There is no such
word of any length.** This is a native enumeration, independent of the
Lean proofs above. It also covers clocks assembled from any number of
pieces that deposit persistent words on their two sides, under the
specific condition below.

At history p call a digit safe if it preserves p and emits a nonempty
word of safe digits. Compute the largest such alphabet by repeatedly
deleting violations. A piece going from p to q may emit L followed by
the original piece followed by R. Here L uses only safe digits at p
and R only safe digits at q. Either or both may be empty. This permits
the additions made by the actual writers.

1. For any nonempty piece, map each position of the reproduced middle
   word to the parent position that emitted it. This map is nondecreasing.
   Starting at the first position and iterating therefore reaches a
   fixed position. Its parent emits a copy of its own digit. The search
   tries every such anchor at every possible intervening phase history.
2. On either side of that digit, the unpaired output of the anchor
   forces the next input digit. Keep consuming those forced digits and
   appending their images, working outward. In the leftward direction
   invert the permutation on phase histories for that digit.
3. When the pending output empties, the remaining part on that side can
   be handled as a separate piece by the same argument. If the pending
   output consists entirely of safe letters, the endpoint history can
   never change again and the pending output cannot empty. This gives
   a productive edge. An exact repeat of a pending word and history
   before either stopping case precludes both outcomes.
4. Connect the resulting edges by matching histories. Track whether
   any productive edge was used. A resource guard aborts the search
   instead of counting an unfinished expansion as a failure.

There are 15,625 anchors, 14,915 exact edges, 708 productive edges
and two repeats. The longest completed one-sided expansion consumes
1,476,279 digits. From H the rotation is unreachable in both layers.
Among all nonconstant histories of length six, 30 reach their rotation
by exact edges and none does so with a productive edge.

```sh
lake build Rule30.BobbinLogicReturnWingsChoice
python -m research.bobbin.logic_return.bobbin_logic_return_wings 3 1 4
python -m research.bobbin.logic_return.bobbin_logic_return_wings_choice 1 0 0
python -m unittest tests.python.bobbin.test_bobbin_logic_return_wings
python -m unittest tests.python.bobbin.test_bobbin_logic_return_wings_choice
g++ -O3 -std=c++17 research/bobbin/logic_return/wings_clock.cpp -o /tmp/wings
/tmp/wings
```

## A branch that keeps the other count live

[Live](../../../Rule30/BobbinLogicReturnWingsLive.lean) accepts every x,
including arbitrarily large values. Only y has an address restriction.
Changing the last clock response from 3 to 0 keeps the first register
alive. The controller is prepared once from k and two continuations.

| y mod 5 | First exit phases | After alignment | Carried count |
|---:|---:|---:|---:|
| 0 | 3140 | 3341 | x + 4 |
| 3 | 1021 | 1443 | x + 2 |

After 6k + 41 sweeps the selected continuation receives the carried
count as a run of twos. Each original and newly produced counter cell
separately returns as one two on both branches. The controller pieces
to either side produce 1 + 3 extra cells on the first branch and 2 + 0
on the other. [Carry](../../../Rule30/BobbinLogicReturnWingsCarry.lean)
verifies these equations for every count. The second count has been
consumed. [SelectLive](../../../Rule30/BobbinLogicReturnWingsSelectLive.lean)
verifies both packet banks on both possible histories.

[Affine](../../../Rule30/BobbinLogicReturnWingsAffine.lean) uses the selected
program to multiply the live count by any product of powers of 2, 3 and
5, add any nonnegative integer, then start a [Trio](Trio.md) program.
The new low digit can select another multiply-add on the quotient.
`Live.twoTests` covers all six branches and arbitrary successors.
`Live.halt` gives exhaustion equivalence for any supported finite-depth
computation that reaches a stop instruction within its budget.

For example, starting at k = 1 with both counts zero produces x = 6,
y = 3. This selects x + 2 = 8, then triples it to 24. Its last base-five
digit is 4, selecting a second operation on the quotient 4. The second
operation produces 6 × 4 + 3 = 27 and continuation `42302`.
[The replay](bobbin_logic_return_wings_live.py) checks the full binary
queue using shared repeated pieces. The two-test run takes 244 sweeps
and 1,758,569,082,392,920 commands. It starts with 101,970,816,386,606
bits. These are large preloaded programs. The new arithmetic uses
freshly generated data, and the clock and later instruction supply
still need a recurrent construction.

```sh
lake build Rule30.BobbinLogicReturnWingsAffine
python -m research.bobbin.logic_return.bobbin_logic_return_wings_live 1 0 0 --again
python -m unittest tests.python.bobbin.test_bobbin_logic_return_wings_live
```

[The moving-head array](Rack.md) extends the live branch to any number
of registers and to a 32-sweep cyclic-tag update.
