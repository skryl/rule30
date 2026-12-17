# Lace · Bobbin compares two strings and grows the mismatches

Take two arbitrary equal-length binary strings. Pair the bits in order.
One fixed cyclic tag program, [Bobbin](../../forward_loom_bobbin/fifo/README.md),
empties iff **the two strings are identical**. A failed comparison
preserves an ordered record of the disagreements. Some failed
comparisons grow the tape without bound.

The comparison is on **interleaved** inputs. A finite automaton could
also decide this equality test. The additional result here concerns
which records the running queue generates, retains and rewrites.

## Input

Write X = 01000 and Y = 00100. Each pair `a,b` contributes twenty
records. Substitute X for 0 and Y for 1 at every occurrence.

    X a bbbb aaaaa b aaaa XXXX

End the entire list with XXX and a single binary zero. This gives
`100n + 16` bits for n pairs. Each bit controls fixed, disjoint
positions. Encoding requires no comparison. The appendants in order
are 10000, 00100, 01000, 0 and 00110.

## What survives

A turn consumes every symbol that was present at its start. In the
table, each digit denotes the absolute position modulo five of a high
in the new queue. A dash denotes no high. Concatenate the entries in
the original order. The write position is 4 after each listed turn.

| a b | After turn 2 | After turn 3 | After 3 + 3m turns |
|---|---|---|---|
| 00 | – | – | – |
| 11 | 3¹⁵ | – | – |
| 10 | 3 2⁵ 3⁴ | 1⁵ | 1⁵ |
| 01 | 4⁵ | (12)⁵ | (1ᵐ⁺¹ 2)⁵ |

After turn 3, the write position stays at 4 and every surviving high
has at least one child outside residue 3. One mismatch is enough to
prevent exhaustion forever. Every 01 contributes five more highs every
three turns. For example, 10 vs 01 gives 15, 20, 25, … highs at turns
3, 6, 9, … .

On equal inputs of length n with h ones each, the first empty
command count is **220n + 34 + 75h**. For example the empty strings
give 34 and two copies of 1011 give 1139. Write M = 20n + 3 for the
number of records. Two turns take 10M + 1 commands. Each X gives a
zero and each Y gives 01000 in the resulting tape. The third turn
costs M + 4·15h commands and writes 15h more zeros. These drain.

## How a generated value controls a later write

Number commands from zero. At the start of turn 3 add the printed
length of every preceding pair to the current command number. Call
the resulting number t. The head at t + 2 is a. The head at
t + 3 + 4a is b. Thus a changes the instruction used for b.

| a | b | Command for b | Output at that command |
|---|---|---|---|
| 0 | 0 | t + 3 | empty |
| 0 | 1 | t + 3 | 00110 |
| 1 | 0 | t + 7 | empty |
| 1 | 1 | t + 7 | 0 |

[Head](../../../Rule30/BobbinLaceHead.lean) and [Write](../../../Rule30/BobbinLaceWrite.lean)
prove both bits at actual moving taps and the exact tape after each
write. They use the ordinary unedited Rule 30 queue. An external reader
still authenticates the command visits. They supply no local detector.

## Verification

[Code](../../../Rule30/BobbinLaceCode.lean) · [Equivalence](../../../Rule30/BobbinLaceEqual.lean)
· [Growth](../../../Rule30/BobbinLaceGrow.lean) · [Timing](../../../Rule30/BobbinLaceTime.lean)
· [First empty](../../../Rule30/BobbinLaceDate.lean)

```sh
lake build Rule30.BobbinLaceWrite
python3 -m research bobbin_lace 10 01
python3 -m unittest discover -s tests -p test_bobbin_lace.py
```

The Python tests compare every pair through length five for three
growth cycles. An additional direct replay pops one symbol at a time on
all length-three pairs. The infinite statements are proved in Lean.
