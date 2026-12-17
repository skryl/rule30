# Finite circuits select actual Bobbin exhaustion or an exact continuation

Fix the one cyclic tag table `(10000, 00100, 01000, 0, 00110)`. Given a
finite Boolean circuit, put one independent fixed-width slot per input on
its initial tape. All inputs have equal tape length. The circuit and its
wiring occupy the same remaining cells in every case. **The tape becomes
empty exactly when the output is true.** Every input and gate result also
produces a genuine high command, in order.

The compiler can instead end with a branch to either of two programs.
The selected X/Y tape appears in full at command phase zero. From then
on the commands, phases and whole queues agree indefinitely with the
chosen fresh run. This works even when the two continuations have unequal
lengths or run forever.

These are source theorems. The construction consumes a finite bank
prepared for that circuit. It does not give indefinitely reusable
gates, establish universality of this table or implement these general
tapes and their readout in Rule 30.

## How the choice works

Use the [one-position FIFO](../fifo/README.md). The write
phase is the absolute position of the end of the queue modulo five.
A sweep consumes exactly the queue present at its start. During the
sweep, only residue 3 advances the write phase and only residue 4 puts
two new ones on the queue.

[Exact](../../../Rule30/ForwardLoomBobbinExact.lean) checks ten short residue
words, five for each side. Start with a write phase of 1 or 3. Each
word restores that phase at the end of *each* of four sweeps. The west
word for residue r yields r alone after four sweeps at phase 1 and
nothing at phase 3. The east words do the opposite. This phase
restoration makes the checks compositional. Concatenate west words
for any u, then east words for any v, to obtain precisely u or v.
A fifth sweep can put the entire FIFO into **either prescribed state**
including its new write phase. This uses the inverse construction
`key` separately on each branch.

[Slot](../../../Rule30/ForwardLoomBobbinExactSlot.lean) adds two silent words of
lengths 5 and 24. They make the length of slot i independent of its
truth table, at the cost of generous padding. Slot i has residue length
`cap(i)+96`, with `cap(0)=520` and
`cap(i+1)=650*(cap(i)+96)+520`.

[Bus](../../../Rule30/ForwardLoomBobbinExactBus.lean) places a controller first
and the slots in reverse chronological order. The initial phase 1 acts
as a fixed extra false bit. Each group of five sweeps does three things.

1. All slots select a branch according to the current bit.
2. On the fifth sweep, the controller resets the local write phase to
   zero. Each later gate keeps only its selected subtree and leaves this
   phase at zero.
3. The last slot consumes itself, setting the next shared phase to 1 for
   false or 3 for true. One final group after all slots have disappeared
   produces the requested destination, with no residual control digits.

[Input](../../../Rule30/ForwardLoomBobbinExactInput.lean) installs the program
using only X = 01000, Y = 00100 and one final zero. Each residue r
takes six records of which the record at zero-based index
`(r+3) mod 5` is Y and all others are X. Two ordinary sweeps load
the program. Theorems `layout` and `sameWidth` separate the operand
positions from the fixed equipment. The input slots are constants and
the gate slots encode functions on earlier bits. The compiler never
needs to evaluate the circuit on its input.

[Result](../../../Rule30/ForwardLoomBobbinExactResult.lean) proves that a run
with m inputs and gates combined reaches the exact selected FIFO after
`2+5*(m+1)` sweeps. For exhaustion, true chooses phase 0 and no ones,
so any remaining zeros drain. False chooses phase 4 and the single
residue 0, whose descendants survive forever. Theorems `generated` and
`increasing` give strictly ordered high commands. False writes Y at
phase 1. True writes the single zero at phase 3. These events can be
observed, and the exhaustion decision requires no observer.

[Resume](../../../Rule30/ForwardLoomBobbinExactResume.lean) uses the destination
with write phase 0 and residues 2 for X, 1 for Y and a final 3. One
further sweep writes exactly the selected X/Y program with its trailing
zero. Theorem `continuation` gives all future queue equalities. Theorem
`arbitrary` extends the exhaustion equivalence to arbitrary raw binary
Bobbin programs through the existing fixed compiler.

## Replay

```sh
python -m research forward_loom_bobbin_exact
python -m research forward_loom_bobbin_exact --nand
python -m unittest discover -s tests -p 'test_forward_loom_bobbin_exact.py'
```

The [replay](forward_loom_bobbin_exact.py) runs the actual FIFO
transduction with shared concatenations for repeated pieces of a
huge tape. The simulator stores lengths, counts of 3 and the first
digit, and recursively transforms concatenations at the correct
phases. `Pool.symbol` gives random access to the literal input.
Circuit values are used as an independent test oracle. A four-NAND
XOR has 3,385,687,533,239,721,031 initial tape cells in this compiler.

| Input | Six high writes in order | First empty command count |
| --- | --- | --- |
| 00 | Y Y 0 0 0 Y | never |
| 01 | Y 0 0 0 Y 0 | 9025860486393584120 |
| 10 | 0 Y 0 Y 0 0 | 9025434933888315435 |
| 11 | 0 0 Y 0 0 Y | never |

The script also runs an independent small dispatch example one raw
command at a time. Changing two cells selects the phase-zero tape for
10 at command 38,490 or 1001 at command 38,205. This example directly
installs a selector through a short raw preamble. The Lean circuit
theorems use the uniform X/Y installation above.
