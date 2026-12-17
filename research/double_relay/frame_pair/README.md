# Two independent natural inputs and a live INCY or DECY choice

The same 32-label machine starts at one fixed label for **every
pair of natural numbers X and Y**. Both registers accept ordinary
little-endian binary values. Neither needs a scaling factor, a
disjoint field within the other counter or an arithmetic sum
prepared by the installer.

Its observed instruction stream comes from five simultaneous bits
on one Rule 30 orbit. At the fixed detector, halt is equivalent to

```
(X mod 2) XOR (popcount(Y) mod 2) = 1.
```

[Pair.binary](../../../Rule30/DoubleRelayFramePairInput.lean) proves the source
simulation, complete instruction reports, two stationary alarms and
oscillator verdict for all binary inputs. This is a particular
two-counter program. Its control table and the reduction to the
parity condition are specific to this construction.

## The machine

The 21 ordinary [Fold labels](../fold/README.md) remain unchanged.
[Eleven new labels](../../../Rule30/DoubleRelayFramePair.lean) precede them.
Let A and B be the input register values.

1. Start in even mode. Each positive DECX in even mode selects INCY
   and enters odd mode. Each positive DECX in odd mode selects DECY
   and returns to even mode. That Y decrement always succeeds. After
   i positive turns the registers are A−i and B+(i mod 2).
2. At X zero, even mode enters the ordinary Fold program. Odd mode
   undoes the pending increment of Y, then enters a copy of the first
   Y drain with complemented remainder logic. Both enter the drain
   on X = 0 and Y = B.
3. Write B as 4n+2b+l. The drain pays n units into X and reduces Y
   to the bit `(A mod 2) XOR b XOR l`. Both modes now use the same
   credit strip, later Y drains and final judgment of the ordinary
   Fold table.

At every instruction, the report identifies the label, zero-test
outcome if any and next label. [Run.exact](../../../Rule30/DoubleRelayFramePair.lean)
checks those reports against the actual source states.
[Observed.live](../../../Rule30/DoubleRelayFramePairSimulation.lean) couples
the run to physical frame positions with no detector match during
the positive wait for any source step. The exact size and parity
calculations are proof obligations. The observer does neither.

## Five raw cells

As in [Frame](../frame/README.md), find the rightmost one and
start immediately to its west, at C. Read C, C−18, C−40, C−62 and
C−84. Advance 143 ticks and move 99 sites west until the ordinary
judgment code. The same rule applies at all widths.

The head C carries q. The next three cells are a primary code. The
last distinguishes the two interpretations. A fixed lookup of the
primary code gives the expected fourth pin of an ordinary frame.
For an initial task the header flips two digits together, changing
this pin and preserving q. [Pair.identify](../../../Rule30/DoubleRelayFramePairTag.lean)
proves the raw distinction. The two code sets are

| Primary pins | Initial task | Ordinary frame |
|---|---|---|
| 000 | Idle | Idle debit |
| 001 | Positive X turn | Full Y debit |
| 010 | Leave X bank | Idle credit |
| 011 | Full first Y debit | Nonfinal X credit |
| 100, 101 | First remainder b = 0, l = last pin | Ordinary remainder |
| 110, 111 | First remainder b = 1, l = last pin | Last credit or judgment |

Here “last pin” in the initial remainder means C−62, the last of the
three primary pins. A primary 111 on an initial task cannot stop
the observer. No data flags or input lengths are carried between
frames. The moving observer and its uniform clock are external.
The terminal detectors remain stationary.

## Physical switches on the same orbit

At an active X frame the head is q. The first body instruction
starts 78 ticks after launch. [Pair.selected](../../../Rule30/DoubleRelayFramePairPayment.lean)
tracks the actual sign and its successor.

| Relative tick | Site | Reading |
|---|---|---|
| 89 | C−61 | DECX sign q |
| 91 | C−63 | PC selector q for INCY on zero, successful DECY on one |
| 102 | C−70 | New sign 1−q |
| 143 | C−99 | New mode 1−q at the next frame |

Flip exactly the first listed sign at any chosen positive X turn.
[Pair.intervention](../../../Rule30/DoubleRelayFramePairEdit.lean) gives two
live continuations, including the opposite Y instruction and the
full remaining run. At the decision, both have the same remaining
X and the same underlying operand B. The represented current Y
includes the pending increment, so the two configurations have
Y = B and Y = B+1. [Payment.reversal](../../../Rule30/DoubleRelayFramePairPreserve.lean)
shows that the operations exchange these two values.
`Payment.all` preserves the entire lower half-line and all four
command cells at every later frame, while the head remains opposite.
The stationary verdict reverses, with earlier column history retained
through the pair straddling the edit.

The first Y remainder physically combines the two banks.
[Pair.contact](../../../Rule30/DoubleRelayFramePairContact.lean) reads the
accumulated X mode at launch. At tick 104 the original low Y digit
l appears at C−90. At 117 the next digit b appears at C−99 and
`q XOR l` at C−81. Their sign at tick 128, C−88, selects the last
remainder instruction. At 143 the new low `q XOR l XOR b` occupies
the same C−99 as b. The generated value drives the ordinary
[Fold credit strip](../../../Rule30/DoubleRelayFrameSwitch.lean).

## Input and cost

The binary word is a unary X field length, a zero separator, then
the X bits and the Y bits, little-endian within each field. The X
width a may include high zeroes. Remove redundant high Y zeroes
and let w count the upper Y bits, with at least one upper bit.

Each X bit controls 1, 2, 4, … copies of its corresponding task
with no active count supplied. One mode-dependent exit follows.
The remaining frames use Y literals and constants. In particular
the same Y commands work for every X mode. The literal choices
are independent at command level. The triangular inverse can
change other initial patch cells when one input changes.

The exact number of frames is `2^a + 2·2^w − w − 1`. With m
equal to eleven times this count, the patch has at most
`(365m+456)/3` cells between period-143 west and blank east.
Its cost is exponential in binary width. On positive inputs the
first 00 at site 2 and first 000 at sites 1 through 3 occur at
`D = 13m + 53 + 26·Window.index(13m)`. The first missing high on
the 11-tick column rhythm occurs at D+1. Negative runs stay silent
on both alarms and retain the rhythm forever.

## Replay

```sh
lake build Rule30.DoubleRelayFramePairContact
python3 -m unittest discover -s tests -p test_double_relay_frame_pair.py -v
python3 -m research double_relay_frame_pair 3 6
python3 -m research double_relay_frame_pair 3 6 --edit 1
```

The ordinary run gives nine frames and thirty instructions.
Its three X switches at (tick, site) = (89, 12143), (232, 12044)
and (375, 11945) select INCY, DECY and INCY. The first 00 starts
at 23908. Flipping only the second sign selects INCY there and
DECY at the third switch. The changed mode skips the undo
instruction and leaves the detector silent forever.

The tests exercise all thirty nonterminal labels, compare every
ordinary dispatch with an independent source interpreter and
sample signs, command cells, writes and the detector column
directly from the Rule 30 row.
