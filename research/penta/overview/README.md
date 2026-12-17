# Five binary appendants suffice for two counters

[Penta.Fixed.correct](../../../Rule30/PentaFixed.lean) gives one fixed
five-phase cyclic tag system and a computable input encoding with this
property for every finite two-counter program `p` and configuration `s`.

```lean
Halts CTS.next CTS.halted (CTS.initial source (input p s)) ↔
  Halts (Two.step p) (Two.stopped p) s
```

The predicate on the left is actual tape exhaustion. There is no
instruction budget, oracle, or preloaded sequence of machine decisions.
[Five.correct](../../../Rule30/PentaFive.lean) first compiles a separate table
for each program. Applying it to the [fixed two-counter
interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean) moves the whole
instance into the input. The definitions of both tables and inputs are
executable Lean data. The fixed table is far too large for routine
materialization.

This is a universality result for the cyclic tag **source**. The
[original Bobbin table](../../forward_loom_bobbin/overview/README.md) is different and its
power remains open. Transferring the result through a moving Rule 30
reader leaves the separate question of an intrinsic Rule 30 alarm.

## Exact source theorem and scope

[Two.CM](../../../Rule30/TwoCM.lean) formalizes the machine of
[Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
An increment falls through. A decrement falls through at zero and
otherwise subtracts one and jumps to its explicit destination. A
missing instruction halts. The Lean adapter preserves both counters
at every step and maps every out-of-range address to the halt label.
[CM.terminates](../../../Rule30/PentaCM.lean) proves the equivalence between
a finite terminating run under that partial semantics and exhaustion
by the single fixed five-appendant system. The proof includes the
paper's Example 3 for every pair of initial counter values.

Undecidability of CM2 halting is the external theorem. The Lean
reduction produces the source tape without running the machine.
The [moving visits](../visits/README.md) on one Rule 30 evolution give
the same answer with an external scheduler. Its unbounded registers
and selection of observation dates remain outside Rule 30.

```sh
lake build Rule30.PentaCM Rule30.PentaCounterCost
```

## What the five rules do

Each command pops one bit. On a high bit it appends the word in the
current phase. The phase advances every command. Encode a digit by a
length-five word whose only high sits at that zero-based index.
Concatenation gives the encoding `E`. Here `P` is one finite word of
digits. It depends only on the program.

| Phase | Appendant | New high positions, modulo 5 | Advance of the tail |
| --- | --- | --- | --- |
| 0 | 10000 | p | 0 |
| 1 | 10 | p | 2 |
| 2 | 10000 | p | 0 |
| 3 | 0 | none | 1 |
| 4 | E(P) | p added to each digit of P | 0 |

The variable `p` in the last two columns is the position of the next
free tail cell modulo five. The proof can therefore track just the
ordered high positions and the tail phase. [Binary.correct](../../../Rule30/PentaBinary.lean)
relates the compressed description to every raw binary sweep. A final
suffix of zero bits is consumed before the binary machine stops.

## How the directory selects a word

In one sweep each old high is consumed once. Record the incoming and
outgoing tail phases of a block on several consecutive sweeps.
[Maps](../../../Rule30/PentaMaps.lean) composes these traces across neighboring
blocks and across time.

Two incoming traces `0000` and `2030` represent one control bit. For
each digit and each bit, [Select](../../../Rule30/PentaSelect.lean) gives a
fixed word of 27 to 51 digits. Over four sweeps it returns the digit if
the incoming trace matches its bit, and vanishes otherwise. In both
cases the outgoing trace equals the incoming one. No intermediate
command calls rule four. Lean checks all twenty cases by reduction.

Represent a pair of words by replacing every digit of the first with
its zero selector and every digit of the second with its one selector.
Four sweeps select exactly one whole word. Recursive pairing makes a
directory. Its first query bit is a live carry. Remaining bits give
the [address](../../../Rule30/PentaIndex.lean) of a letter, least significant
bit first. The directory is the fifth rule's payload `P`.

## How the next query is generated

Repeated threes advance the phase without creating a high. A zero
writes the current phase. These operations let [Key](../../../Rule30/PentaKey.lean)
build a word that emits any prescribed finite sequence of digits with
prescribed initial and final phases. Nesting the construction routes a
whole phase trace. A switch can route the address while passing either
carry through unchanged.

A [frame](../../../Rule30/PentaFrame.lean) contains a front adapter, a single
four, and a back adapter. The front supplies the current letter address
alongside the carry. The four calls the directory. The back prepares
the next carry. The directory entry emits the frames of the instruction's
output letters. There is no recursive definition of finite strings here.
The frame uses the digit four without containing the directory, so the
frames can be built first.

For an alphabet of size `m > 0`, put `d = floor(log₂ m) + 1`.
Each round performs `5 + 4d` full sweeps. A prefix of the output can
carry one extra key layer. Reading this prefix once more recovers its
output and rotates it behind the rest of the tape. A distinguished
last frame can shift the phase trace by one sweep. Its answer then
supplies the carry for a whole scan. The [scan](../../../Rule30/PentaScan.lean)
and [walk](../../../Rule30/PentaWalk.lean) proofs show these are cuts of one
continuous FIFO computation.

[The counter controller](../counter/README.md) uses this broadcast to send
a zero test to both registers and every cell of their control labels.
The [compiler](../../../Rule30/PentaCompiler.lean) proves exact reachability of
empty on every legal controller making progress. Each live round
consumes at least one high. An empty high queue stays empty, excluding
a spurious stop between instruction boundaries.

## Replay

```sh
python -m research penta_compiler 4 1
python -m research penta_compiler 4 1 --uncut 570
python -m unittest discover -s tests -p 'test_penta_compiler.py'
```

This three-label program transfers X into Y and halts. Its fifth
appendant has 21,192,224,704,656,363,299,368,474,655 bits. A shared
graph represents each concatenation exactly. Applying a sweep to a
pair uses the left child's outgoing phase as the right child's incoming
phase. The graph also supports random access to each individual bit.

The first replay compares the exact high queue after every controller
round with the independently compiled next configuration. The second
uses only full tag sweeps, with no controller queries or extra cuts.
Both finish with zero highs at tail date
14,095,695,958,055,130,890,355,774,363,255. The tail date counts the
initial input and every binary bit born so far. Once the last high
disappears it is the exact binary exhaustion date. The tests also
execute two complete rounds on a small table bit by bit.
