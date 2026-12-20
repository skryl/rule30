# A binary continuation for the two-stack comparison

The [two-stack comparator](../../../Rule30/BobbinLogicTailMirrorSource.lean)
takes independently encoded words x and y. Append an extra bit string
after the existing input. The extra string depends only on **the length
of y and the target program w**. It can dispatch any binary program on
the original five-appendant source.

| Relation | What the binary queue does |
| --- | --- |
| x < y | Enters a repeating command cycle |
| x = y | Joins the run of w exactly, down to the bits and command phase |
| x > y | Reaches arbitrarily large lengths |

[Compare.branch](../../../Rule30/BobbinLogicReturnCompareRaw.lean) proves
all three regimes for every pair of finite words and every program.
[Compare.binary](../../../Rule30/BobbinLogicReturnCompareControl.lean)
gives the exhaustion rule. The combined run empties exactly when x = y
and the run of w empties. No external state change or restart is used.

The result is about the five-rule cyclic tag source. It lets a matching
comparison invoke another comparison, arithmetic code or any other
binary input. The continuation is compiled into the initial tape. An
unbounded sequence of fresh comparisons on computed data still needs a
way to regenerate the control, and Rule 30 universality remains open.

## A run with three possible outcomes

Hold y = `0101` and w = `101101` fixed. The same 7,860,602,880-bit
extension is used in each row.

| x | Initial bits | Sweeps to checkpoint | Commands at checkpoint | Outcome |
| --- | ---: | ---: | ---: | --- |
| `0100` | 7,966,784,007 | 16 | 12,797,717,327 | Cycle |
| `0101` | 7,969,583,367 | 21 | 12,805,003,141 | Launch |
| `0110` | 7,966,861,767 | 12 | 12,797,651,742 | Growth |

At launch, the tape is `1000001000010000` and the next command is 1,
counting from 0. These are also the exact tape and phase after the first
six commands on w. Every subsequent command on the two runs agrees.
The mismatch checkpoints are the first disagreements. The launch
checkpoint includes one final sweep to synchronize the raw tapes.

## How the suffix works

The comparator represents a bit by a pair of framing symbols. It
terminates the right operand with one extra symbol. Each symbol consumes
two complete sweeps when the bits match. The suffix holds one layer per
symbol, for a total of 2|y| + 1. On a match the pair of sweeps
removes one layer. On a mismatch the current layer shifts into the same
persistent alphabet as the rest of the comparator. The additional bits
leave the mismatch behavior intact.

After the last matched symbol the comparator leaves two high bits
at residue 2. At the end of the suffix sits a
[small encoder](../../../Rule30/BobbinLogicReturnCompare.lean)
for the chosen target state. To emit a single high at residue d with
incoming cursor p, write the following sequence of high residues.

```text
3^k  2  3^(5-k)        k = (d − 1 − p) mod 5
```

Every 3 advances the write cursor by one and emits no high. The
2 emits a high at the next position after the current cursor.
The five 3s together restore the cursor. This allows arbitrary words
of high residues to be written. A final short run of 3s sets the target
cursor.

The first sweep changes the comparator's two residue-2 highs into
two residue-3 highs. The next sweep consumes these and enters the
payload at cursor 4. One encoding layer for cursor 2 followed by
another for cursor 4 produces precisely the state obtained by scanning
w. One further sweep then gives **literal binary equality** with the
first sweep on w, including any zeros between highs.

The exact cost of the extension for a program with h high bits and
length m is 5 × 6^(2|y|+1) × 6 × (6h + ((m+1) mod 5)) bits. The
cost grows exponentially with the right word's length. The replay
represents repeated substrings by shared nodes and executes the binary
appendants at their actual phases.

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnCompareRaw
python -m unittest tests.python.bobbin.test_bobbin_logic_return_compare
python -m research.bobbin.logic_return.bobbin_logic_return_compare 0100 0101 101101
python -m research.bobbin.logic_return.bobbin_logic_return_compare 0101 0101 101101
python -m research.bobbin.logic_return.bobbin_logic_return_compare 0110 0101 101101
```
