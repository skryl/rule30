# A physical transfer between two base-four counters

[Duplex.source](../../../Rule30/TwoDuplexSource.lean) implements a fragment of
any two-counter program on a single Rule 30 orbit. Begin at a DECJZ X.
If X is empty, take the zero exit. Otherwise debit X and execute the
instruction at the nonzero exit, which may be INC Y or DECJZ Y. On
the latter path a fresh physical test determines whether Y was empty.

Both initial amounts are arbitrary naturals. A finite patch between
blank tails supplies just their digits, a fixed command and one
intermediate gate. The installation does not supply either zero
test or any intermediate carry. The sampled output determines the
next instruction and both amounts without access to the inputs.

For example, a unit transfer starting at (64,63) changes all the
digits of both registers. Keep the same seed and invert just the
X terminal cell at site −32 on tick 32 in a separate experiment.

| Time | Physical sample | Ordinary | Edited |
|---:|---|---:|---:|
| 32 | X terminal at −32, before any edit | 0 | 0 |
| 40 | Report at −36 | 0 | 1 |
| 40 | Command at −40 | 1 | 0 |
| 72 | Y terminal at −72 | 0 | 0 |
| | Result from staggered samples | (63,64) | (63,63) |

The altered path illustrates dependence on the X decision.
It deliberately overrides the source test. The ordinary path is
the one covered by the source-step theorem.

## State and output

In the right-moving frame the update of a packed integer is
`p → p XOR ((p >> 1) OR (p >> 2))`. At a handoff let j be the
ray carrying the command and require the ray j+1 to be high. A
16-cell word occupies rays j−16 through j−1. After eight ticks
j−16 carries the next command, j−15 is high and j−12 reports a
separate bit. In physical coordinates the new command is eight
sites left of the old one.

There are sixteen choices for the pair of functions from one bit
to one bit. [Duplex.At.run](../../../Rule30/TwoDuplex.lean) checks every
one, both incoming values and all eight completions of the relevant
neighborhood. Index the words below by the four truth table entries
next(0), next(1), emit(0), emit(1), least significant first.
Those four entries are themselves raw input cells at offsets 0, 1,
2 and 7 from the left of each word.

```text
352  1809     98  107
316 31277   1590   55
136  6025  25746  163
708  5853   6126  719
```

[Duplex.execute](../../../Rule30/TwoDuplexStream.lean) handles every finite
sequence of such gates. The incoming state physically chooses both
results at each step. A triangular inverse prepares the unread
sequence from the words alone. [Duplex.bits.correct](../../../Rule30/TwoDuplexPacked.lean)
verifies the packed implementation against that inverse.

## Arithmetic and timing

A [Cascade](../../double_tape/cascade/README.md) digit has exactly the same
command, guard and stride. Digits use the two physical sites at
offsets 6 and 3 in their word, read once at its opening and again
eight ticks later in the same moving frame. Within a k-digit bank
the last borrow is high exactly when the debit was enabled and the
original amount was zero. In that case the raw closing digits are
all threes, and the terminal flag selects the natural result zero.
For INC use the complement with respect to 4ᵏ−1 and leave room for
one unit. A debit of that representation raises the decoded amount.

The bridge word 6025 copies the X terminal to its report and sends
the complement into Y. With k X digits and l Y digits, the complete
input occupies sites −16(k+1+l) through 1. The last test is at site
−8(k+1+l) after 8(k+1+l) ticks. The width can grow logarithmically
in each amount. [Duplex.redirect](../../../Rule30/TwoDuplexPair.lean) allows
either value at the handoff and proves that even after the edit
the opening Y digits are unchanged.

The registers are read as streams. Turning the closing digits into
a new pair of input banks indefinitely is still open. The fragment
also needs a way for the program to reuse its exit labels. It does
not establish universality.

## Replay

```sh
lake build Rule30.TwoDuplexStream
python3 -m research two_duplex 64 63 --credit
python3 -m research two_duplex 64 63 --credit --flip
python3 -m research two_duplex 1 0
python3 -m unittest discover -s tests -p 'test_two_duplex.py'
```

The tests compare absolute-site scalar Rule 30 with the packed
implementation, including the intervention. They cover every pair
of two-digit inputs and long carries. The repository cross-check
compares Lean and Python on every initial bit of 32 boards and on
the four physical control cells of each run.
