# A loop of conditional tests

[Run the repeating program](https://rule30.computer/#circuits?demo=programs&mode=branch&word=XH)

A physical trit carries one bit from one test to the next. Start with
0 or 1. At each instruction, choose between two polynomial expressions
using the incoming bit. If the selected value is zero, write 0. In all
other cases write 1. The next test receives this new bit.

A finite list can finish with any certified packet program. A nonempty
list can also repeat forever on a fixed periodic background. In both
versions Rule 30 runs by itself from tick zero.

## Follow two decisions

```sh
make preload_fast orbit_fast
python3 -m research branch --if x 1 --if 1 y --input x=+ --input y=. --future BP
python3 -m research branch --if x 1 --if 1 y --input x=. --input y=. --future BP
```

The two arguments of each `--if` are the expressions for incoming 0
and incoming 1. A dot represents zero. Both initial rows have 113,358
cells in their patch. The second test and the final BP program have
identical initial encodings in both runs.

| Tick | Site | What happens | x = 1 | x = 0 |
| ---: | ---: | --- | ---: | ---: |
| 0 | 8 | Start with 0 | 0 | 0 |
| 37,284 | −19,041 | The 0 branch tests x | 1 | 0 |
| 74,568 | −38,090 | Test y if the previous bit was 1, else test the constant 1 | 0 | 1 |

Each entry is one actual cell at offset 8 in a 16-cell trit.
The replay also checks that BP is ready beside the last trit. No
host-language decision changes the evolving row.

## How a selector works

The [polynomial compiler](../polynomials/README.md) turns P² into a block U that
leaves its input trit unchanged. The block adds zero delay on trit 0
and P² units of delay on trit 1. Let V do the same for Q².
A swaps 0 and 1. The sequence `A U A V` therefore delays by

* P² on incoming 0,
* Q² on incoming 1.

Three copies followed by `B M B` map either starting trit to 2.
The delay remains. Padding rounds the nominal duration up to a
multiple of 384 ticks. The [zero test](../zero/README.md) reads the actual
arrival 36 ticks after that nominal time. The result is encoded as
one of the original two trits and is ready to start another test.
The clock schedule depends on input lengths alone.

## Why the next test is already there

The receiving clock has a known two-bit border throughout the interval
that affects the tape on its left. To prepare the tape, undo one tick in
the frame moving right. Work from the border toward the left. Each
unknown old cell equals the desired new bit XOR the OR of the two
already reconstructed neighbors. Repeat for each tick in reverse order.

This operation takes the **desired future tape** and the known border
trace. It never needs a test result. For a finite program, start at
the last packet and work backward to the first test. Two alternative
starting trits use exactly the same tape on the left.

## Why a finite chain can repeat forever

Consider a whole round of a nonempty fixed program. Let F be the
transformation which takes a tape needed at the end of the round and
returns a tape for its beginning. A single backward step is a four-state
machine scanning from right to left. Prepending the literal packets is
a finite queue of bits. Composing these finite machines gives F.

The outer queue holds at least one cell. Its next output is already
known before it takes the next input. Consequently we can feed that
output straight back to the input, obtaining an explicit infinite tape
Y with F(Y) = Y. The finite machine generating Y must eventually revisit
a state, so Y has a finite beginning and a periodic tail. This computes
a background for the given program. It may have an enormous period.

Start with Y on the left and a trit followed by blanks on the right.
After each round the same entire left tape is present relative to the
new trit. The proof covers every prefix of every iteration. Even an
overwrite with either valid trit at a round boundary leaves the program
ready for arbitrarily many further rounds.

```sh
python3 -m research branch --if 1 zero --input zero= --repeat 4
```

Here `zero=` supplies an empty word, with value 0. The loop flips the
bit every 6,180 ticks and moves 3,209 sites left per round. The first
five bit samples are 0, 1, 0, 1, 0. Replay builds only the part of Y
needed for the requested rounds. Each inverse scan consumes bits from
the nearest end first. More distant inputs cannot affect the part
already produced. Increasing `--repeat` extends the same prefix.

## Scope and verification

The fixed loop carries one bit. The expressions and their supplied
variables repeat with the program. No unbounded store is updated
between rounds. Repeating this control alone therefore gives a
finite-state machine. The missing step is a loop in which the next
test can use changing, growing data.

* [Branch.lean](../../../Rule30/Branch.lean) verifies the selection, arithmetic,
  clock, schedule and every intermediate result.
* [BranchRail.lean](../../../Rule30/BranchRail.lean) verifies the handoff and the
  finite compiler with a final continuation.
* [FiniteDriver.lean](../../../Rule30/FiniteDriver.lean) constructs the fixed
  stream and bounds the sum of transient and period by the number of
  states of the finite machine.
* [BranchLoop.lean](../../../Rule30/BranchLoop.lean) proves the periodic tails,
  the entire return invariant, every intermediate physical bit and
  the effect of overwriting the register.
* [native/preload_fast.cpp](../../../native/preload_fast.cpp) inverts three ticks per table
  lookup. It uses AVX2 or AVX-512 to process independent entries along
  diagonals of the time and byte grid. [native/orbit_fast.cpp](../../../native/orbit_fast.cpp)
  independently evolves the prepared row forward.

```sh
lake build Rule30.BranchLoop
make orbit_fast preload_fast
python3 -m unittest tests.python.general.test_branch
```
