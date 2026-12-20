# Two live counters in the five-rule source

Choose a CM2 program, a starting address and a finite budget k. Three
program words suffice for **every** pair of initial counters, written
once each. One ordinary five-rule run performs the first k instructions,
including conditional jumps. Every 50 sweeps, the whole high-residue
queue equals the remaining program surrounding the two updated counters.
One final block tests for a halt. The binary queue eventually empties
exactly when CM2 has stopped by the budget.

[Stack.stage, bounded and cm2](../../../Rule30/BobbinLogicReturnProgram.lean)
prove this directly for the original Bobbin appendants
`10000, 00100, 01000, 0, 00110`. A sweep consumes every bit present at
its start. The number of individual commands in a sweep depends on the
tape. The program words depend on the budget. The theorem with an
existential budget ranges over different installations.

## Representation

Count the position of each high modulo five, starting at the current
command. These residues are the digits in the following diagram.
A residue zero is a high at phase zero. Its five-bit installation is
`10000`. The write cursor is zero at every instruction boundary.

    front word   0 repeated H(x) times   center word   0 repeated H(y) times   back word

Here H(0) = 0 and H(n+1) = 5 H(n) + 1. For example,
the first four counts are 0, 1, 6 and 31. Each live counter has a
single run. A given pair of counters adds exactly
5·(H(x) + H(y)) binary bits to the three program words' installation.

| Instruction | Read condition | New active count | Control |
| --- | --- | --- | --- |
| Increment | Any m | 5m+1 | Fall through |
| Conditional decrement | 5m+1 | m | Jump |
| Conditional decrement | 0 | 0 | Fall through |
| Halt | Any m | m | Stay stopped through the budget |

The [write path](../../../Rule30/BobbinLogicReturnWrite.lean)
takes each active zero to five zeros. The adjacent program word
contributes one more zero. On a conditional decrement, the
[read paths](../../../Rule30/BobbinLogicReturnPaths.lean)
work for every count 5m+b with b equal to 0 or 1. The case b=0
even works for positive m outside this counter encoding.

## How a live count chooses the next program

After 14 sweeps on the active run, each full group of five zeros has
preserved the entering cursor on every sweep. The extra zero, if
present, has advanced the final cursor from 0 to 1. This affects the
next controller at the ordinary queue boundary. The paths for the
next seven sweeps route the two alternatives of a
[packet](../../../Rule30/BobbinLogicReturnSplit.lean). Each of the
three program words carries such a packet. Adapters adjust the phases
before and after each packet, letting the same bit select all three
next program words.

At the 50-sweep boundary every complete group of five has yielded
one zero. The extra zero has disappeared. The passive counter
survives the same phase change. Its adapter takes each of its
zeros to `2` on one path or `12` on the other, then back to a single
zero. The phase change reaches the back of the active register one
sweep earlier than it reaches the front again. Two different
placements of this seven-sweep window handle the two possible
register orders. [Stack.leftDigit and rightDigit](../../../Rule30/BobbinLogicReturnBanks.lean)
cover either read and arbitrary next program words on each branch.
The earlier [single-register version](../../../Rule30/BobbinLogicReturnStack.lean)
uses 49 sweeps and a run of fours.

The final test clears the two counters. A halt yields the state
with no highs. Otherwise the state has one zero residue at cursor
zero, which keeps regenerating itself. These outcomes concern the
five-rule source. A physical Rule 30 implementation needs a separate
orbit and alarm proof.

## The exact remaining equations

[Cycle.ok](../../../Rule30/BobbinLogicReturnChecks.lean) is an
executable test for a **fixed** triple per control label. Use
`Sends s u t v` to say that starting with word u and the sequence of
entering phases s, the 50 exit phases are exactly t and the whole
descendant word is v. The following phase paths are defined in
[Paths](../../../Rule30/BobbinLogicReturnPaths.lean) and
[Write](../../../Rule30/BobbinLogicReturnWrite.lean).

| Operation | Front path | Center path | Back path |
| --- | --- | --- | --- |
| Increment x | still → grow | grow → still | still → still |
| Increment y | still → still | still → grow | grow → still |
| Test x | caller → operand | reply → spare false | spare false → reply |
| Test y | caller → spare true | spare true → operand | reply → reply |
| Halt | still → clear | clear → clear | clear → still |

For each path, u is this label's corresponding control word. The
target v is the corresponding word at the next label. An increment
prepends one zero to the target immediately after the active
register. A halt targets three empty words. Test rows must pass
for **both** b values with their respective destinations.
These conditions are exact for this choice of word boundaries,
ancestry and phase paths.

[Cycle.cm2](../../../Rule30/BobbinLogicReturnCycle.lean) proves that
**if** a table passes these tests, one installation per input works
for the entire run of that CM2 program, with no budget argument.
An effective construction for a universal table remains open.

[The length obstruction](../../../Rule30/BobbinLogicReturnCost.lean)
rules out simply equating the current inline program words around
a loop. The front word strictly shrinks on every instruction, and
a test requires a front word longer than 40 times the sum of both
successors' front lengths. This is a property of the specific
compiler. Other solutions to the phase equations are still possible.

## Allowing different words and extra zeros

There is a less restrictive way to close the cycle. For a word u
let act(u,s) be the exit phases on a supplied sequence s. Write
u ≡ v if act(u,s) = act(v,s) for **all finite** s. This includes
arbitrary future interactions. [Same.context](../../../Rule30/BobbinLogicReturnAction.lean)
proves replacing either word by the other inside any two neighboring
words preserves eventual queue exhaustion. This only compares the
halting outcomes. Intermediate binary tapes can differ.

Substitute the following check for each path from s to t in the
table. For every suffix z, require act(u, s ++ z) = t ++ act(v,z).
Equivalently the phases match and the descendants of u along s
are equivalent to v. Each label can now admit a family of controller
triples, even infinitely many, provided every triple meets these
conditions for some successor in the required family on each branch.
[Flexible.cm2](../../../Rule30/BobbinLogicReturnFamilies.lean)
proves the same source halting equivalence from this weaker condition.
There is no run-time replacement step.

A further [extension](../../../Rule30/BobbinLogicReturnCredit.lean)
allows independent register formats. Pick a digit δ in {0,1} and a
reserve r ≥ 0 per register. Encode a count n by U(n) + 5a zeros
for a control-dependent offset a ≥ 0. Here U(0) = 5r + (1 − δ)
and U(n+1) = 5U(n) + δ. The original code uses δ = 1 and r = 0.
Choosing δ = r = 0 gives U(n) = 5ⁿ and inverts the test polarity.
The adjacent program words may together emit k more zeros on
either side of the register. For next offset b, each register
must satisfy the corresponding row.

| Action | Balance |
| --- | --- |
| Keep | 5a + k = 5b |
| Increment | 25a + k = δ + 5b |
| Decrement positive | a + k = 5b |
| Test zero | r + a + k = 5r + (1 − δ) + 5b |

For an unchanged offset, a positive decrement may leave 4a
extra zeros and a zero test may leave 4(a + r) + (1 − δ).
An increment forces a = 0 and k = δ. The
[controller conditions](../../../Rule30/BobbinLogicReturnCreditStep.lean)
and [Credit.Valid.cm2](../../../Rule30/BobbinLogicReturnCreditResult.lean)
give a sufficient criterion for arbitrary-length execution. Finding
a reachable family that satisfies it for a universal program remains
the key open step.

[The anchor graph](Anchor.md) reduces a chosen instruction cycle to three
return equations and the required intermediate prefix checks.

[A finite whole-queue test](Sample.md) removes the need to prescribe
internal paths. [The zero latch](Latch.md) is an actual cyclic test
with an indefinitely recurring zero branch.

## Replay

The [binary replay](bobbin_logic_return_program.py) shares repeated
subwords. It uses only the five appendants once installed.
Its example tests x at instruction 0, jumping to 2 on a successful
decrement. Instruction 1 increments y. Instruction 2 tests y,
jumping to halt at 4 on a successful decrement. Instruction 3
increments x. Starting at (1, 1) thus reaches (0, 0) and stops after
two instructions. With budget 2 the run starts with 75,405,028,731,630
bits and the terminal sweep boundary is at command
1,604,643,118,785,600. With budget 1 it leaves the repeating zero.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_program --budget 2 --x 1 --y 1
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_program
lake build Rule30.BobbinLogicReturnCycle Rule30.BobbinLogicReturnCost Rule30.BobbinLogicReturnCreditResult
```
