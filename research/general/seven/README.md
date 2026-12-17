# Boolean formulas with recurring answers

[Watch the recurring AND result](https://rule30.computer/#circuits?demo=storage&mode=seven&word=11&t=6720)

A finite patch on one fixed period-1099 left tail and a blank right tail
evaluates **every finite Boolean formula**. The encoder uses constants,
copies of individual input bits and their complements. A single physical
cell reports the answer, then the same answer reappears 49 sites farther
left every 112 ticks. The entire left control tape returns with it.

The [five-state construction](../five_pulse/README.md) has the stronger restriction
that copies are uncomplemented and uses two blank tails. This construction
allows complemented copies and gives an elementary time bound.

## Where to read

Let d be the formula depth, with variables and false at depth zero.
The compiled program has at most 4^d active slots. Let N count all slots,
including delays. Start at zero. For the first active slot set N to 1,
then replace N by 8N+2 for each additional active slot.

| Quantity | Value |
| --- | --- |
| Bound on total slots | 3N + 1 ≤ 8^(4^d) |
| Left end of the finite patch | −260 − 7693N |
| Right end | 5 |
| Read number k, starting at k = 0 | Tick 672N + 112k, site 5 − 294N − 49k |

These are large upper bounds. A separate two-slot AND advances a
seven-state register from 0 to 2 to 1 once per true input. Of the three
reachable states only state 1 sets data bit 5. Its first read is at
tick 6720 and site −2935.

```sh
python3 -m research seven --replay
python3 -m research seven --pair
```

The first command evaluates a larger example by the proved permutations
and replays both single-variable inputs directly. The second command
takes longer. It prepares all four two-input AND rows, checks each site
for dependence on at most one variable and advances the physical cones
through three successive reads. It also checks the 1200 cells immediately
left of the register against the recurring control tape. Direct seed
generation defaults to a limit of ten slots. The theorem has no such
limit.

## The control tape

The seven data words, in physical order, are
`001100`, `001101`, `011100`, `011111`, `110001`, `110011`, `110101`.
The two elementary commands have the following effects.

| Prefix immediately left of the word | Ticks | Left displacement | Images of 0 through 6 |
| --- | ---: | ---: | --- |
| `11110101000011001` | 12 | 5 | 6510234 |
| `110111` | 4 | 2 | 1023546 |

One long and one short command, in either order, always take 16 ticks
and move the register 7 sites left. A slot contains 42 such pairs.
The long-then-short pair is a seven-cycle, so each complete slot of
that pair alone is an identity. A fixed left tape ending in a 196-cell
suffix supplies this pair forever. The rest of the tape has period 1099.

A command shields the entire left tape from every right continuation.
Given the desired next tape, solve for an initial tape from right to
left by XOR. If two desired tapes agree on their final r cells, the
corresponding initial tapes for the same pair agree on the final r+23.
This controls how far right a future choice can affect the initial row.

The other direction needs a special property of the repeating tape.
In a frame moving right, an output triple 010 forces the earlier
leftmost cell to 1, independent of all cells to the right. The next
cell recovered on its left is determined uniquely as well. One such
triple per tick, at suitable decreasing positions in reverse time,
prevents a right-side choice from propagating too far left.

The certificate gives 96 positions in 96 successive rows. It lets the
encoder retreat by at most 1099 cells for six pairs, while the near
agreement grows by 138 cells. The same certificate repeats spatially.
The idle slots separate the regions where successive active slots can
affect the seed. Thus no seed bit combines two variables.

## Formula compiler and limits

Each active slot can implement any five-cycle on the first five states.
Each cycle is a commutator of two others. Executing those two cycles
and their inverses, with each pair controlled by one subformula, gives
a conjunction. Negation is a constant cycle followed by a conditional
inverse. An atom selects between an idle slot and one cycle.

The return path preserves the computed state indefinitely. It does
not run the formula again. The program cells are prepared before
launch and the reader moves left. Neither unbounded writable memory
nor detection of a marked event at a fixed site follows.

## Lean checks

| File | Result |
| --- | --- |
| [RoutingTape](../../../Rule30/RoutingTape.lean) | Infinite command tapes and uniqueness on finite prefixes |
| [RoutingSync](../../../Rule30/RoutingSync.lean) | The 010 inverse bound and a checker for successive rows |
| [SevenTape](../../../Rule30/SevenTape.lean) | All data words and right continuations |
| [SevenGround](../../../Rule30/SevenGround.lean) | The periodic tail, recurring prefix and 96 marker positions |
| [SevenStream](../../../Rule30/SevenStream.lean) | Arbitrary finite programs and unbounded returns |
| [SevenSlots](../../../Rule30/SevenSlots.lean) | A separate initial interval for every active slot |
| [SevenFormula](../../../Rule30/SevenFormula.lean) | Size, layout, recurring output and the two-slot AND |
