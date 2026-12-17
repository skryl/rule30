# A register and a conditional decrement in the original five rules

Fix the [Bobbin](../overview/README.md) table
`(10000,00100,01000,0,00110)`. A fixed finite controller on the same
binary tape can increment an unbounded register, test it for zero,
decrement it on the positive branch, and choose the next instructions.
The program is a finite tree. A branch can end by passing control to
any five-rule FIFO state.

The installer writes one program prefix followed by a repeated data
block and a fixed ending. The program does not depend on the starting
value. Every sweep is a sequence of ordinary cyclic tag commands.
The proofs concern this source machine. Reusing the instructions
indefinitely, supporting two independent registers, and obtaining
an autonomous Rule 30 alarm remain open.

## The register

In the [FIFO of one positions](../fifo/README.md), write U(m)
for m copies of residue 4. The state at an instruction boundary has
write phase 4 and tape `controller ++ U(m)`. A register holding k
uses **m = 2·5^k** units. This representation has exponential space
cost in k.

| Instruction | Units before | Units after | Sweeps |
|---|---:|---:|---:|
| Double | m | 2m | 22 |
| Triple | m | 3m | 38 |
| Increment register | m | 5m | 36 |
| Positive branch | 5m | m | 35 |
| Zero branch | 2 | chosen state | 35 |
| Discard register and restart | m | chosen state | 38 |

The two rows at 35 sweeps use **the very same controller**.
[Scale.positive and Scale.zero](../../../Rule30/ForwardLoomBobbinScalePop.lean)
hold for every m, every positive continuation prefix a and every
zero continuation state s. Starting with 5m units gives exactly
`(4, a ++ U(m))`. Starting with two units gives exactly s. Inputs
outside these cases have no promised outcome.

[Scale.executes](../../../Rule30/ForwardLoomBobbinScaleProgram.lean) compiles a
finite tree of increments and conditional decrements. At a leaf,
`keep` preserves the updated operand behind a chosen prefix, while
`restart` discards the operand and enters any specified state.
[Scale.exhaustion](../../../Rule30/ForwardLoomBobbinScaleSource.lean) gives
the equivalence to actual binary tape exhaustion. Each unit occupies
30 raw bits, one Y and five X records in a fixed order. The ending
is XXX and one zero.

## How the branch works

A sweep consumes the tape present at its start. Only a 3 advances
the write phase. The [arithmetic routes](../../../Rule30/ForwardLoomBobbinScale.lean)
specify the phases **at the operand**. A
[prefix constructor](../../../Rule30/ForwardLoomBobbinScaleCode.lean)
works backwards from the desired continuation, encoding those phases
on the tape. The operator does not supply a clock during the run.

For a decrement the first nine operand phases are 324444400.
The following two cases hold
[after those nine sweeps](../../../Rule30/ForwardLoomBobbinScaleFlow.lean).

| Input | Generated operand | Write phase |
|---|---|---:|
| 5m units | m copies of 1122122332334434400400110 | 0 |
| 2 units | 1122122332 | 2 |

After the two initial installation sweeps, that phase difference appears
at the start of raw sweep 12, numbering the initial tape as 0. The
[five-sweep gate](../../../Rule30/ForwardLoomBobbinScaleGate.lean) sees the
phase sequence 04140 on the positive path and 23022 on the zero path.
Two adapters let the [exact selector](../exact/README.md)
use these histories. On the positive path every operand block becomes
2302300213413312012. On the zero path the remaining digits are 33.
The following 21 sweeps deliver the two continuations. Each returned
unit is a genuine high command at phase 4, writing 00110.

The arithmetic search followed repetitions of a word w. If the
number of threes in w is divisible by five, one copy restores the
entering phase. Otherwise five copies do. Splitting the resulting
output into copies of a primitive word gives an exact rational scale
for that edge. Searching return paths found the factors 2, 3, 5
and 1/5. The Lean proofs check the resulting routes directly.

## A direct binary replay

[Short](../../../Rule30/ForwardLoomBobbinScaleShort.lean) uses a shorter fixed
prefix of 45,179 residues. Its [slot and adapter checks](../../../Rule30/ForwardLoomBobbinScaleCheck.lean)
cover this implementation independently of the general prefix constructor.
The zero branch drains. The positive branch returns the decremented
register and remains nonempty forever. The input below consists of
that common prefix, `U(2·5^k)`, and the fixed ending in the raw encoding.

| k | Initial bits | Phase decision at command | Phase | Result |
|---:|---:|---:|---:|---|
| 0 | 1,355,446 | 4,271,597 | 2 | Empty at 4,366,630 |
| 1 | 1,355,686 | 4,273,365 | 0 | Two units at 4,378,553 |
| 3 | 1,362,886 | 4,326,405 | 0 | Fifty units at 4,481,993 |

At command 4,366,607 on the zero run there are two generated highs
of residue 3. Set the low immediately before the second high to one.
The altered FIFO has residues 3,2,3. The next sweep leaves one high
at residue zero and write phase zero. It renews itself forever.
[Short.veto](../../../Rule30/ForwardLoomBobbinScaleEdit.lean) proves the
one-cell intervention and nonexhaustion for the continuation at the
same command phase.

```sh
python3 -m research forward_loom_bobbin_scale 0
python3 -m research forward_loom_bobbin_scale 0 --edit
python3 -m research forward_loom_bobbin_scale 3
python3 -m unittest test_forward_loom_bobbin_scale
```

The replay advances literal binary tapes. The auxiliary `operand`
test separately checks the local phase identities. The infinite
survival and all-input claims use the Lean proofs.
