# One generated high for any two-bit truth table

For every function `g(a,b)` with values in 0 through 4, one fixed
binary controller works on all four choices of two independently
editable bits. On the fourth sweep of Bobbin's original five rules,
the **last high** has absolute phase `g(a,b)`. It executes the
corresponding appendant on the next sweep.

[Gate.bounded](../../../Rule30/BobbinLogicGateSource.lean) proves a
uniform bound of 579 initial bits. A separate search finds controllers
of at most 69 bits including the inputs. All 625 tables and all four
inputs are replayed from the binary source in the Python tests.

This is a single transfer. Descendants of the controller still precede
the result. The fifth sweep appends the selected word, with no guarantee
that all controller descendants disappear or that the machine halts.
There is no invocation of a Rule 30 observer.

## What the input bits do

For each controller digit `r`, install five bits with the only high at
offset `r`, counting from zero. End with `001000b0a`. The rear cursor
is 4 and the initial data highs are `2 1^b 3^a`. The input `b` writes
`00100` when present. The input `a` appends one low when present.
Increments are modulo five.

| Sweep | Entering controller | Entering data | Data before sweep | Data after sweep |
| --- | --- | --- | --- | --- |
| 1 | 4 | 1 | `2 1^b 3^a` | `2 3^b` |
| 2 | `1+a` | `a` | `2 3^b` | `1+a` |
| 3 | `a+b` | `3+a+b` | `1+a` | `b` |
| 4 | `3+a+b` | `g(a,b)−2b` | `b` | `g(a,b)` |

Here a plain `b` in the data column denotes one digit 0 or 1,
including when the bit is false. By the last row, the earlier cursors
`1+a` and `a+b` distinguish all four requests. The [feedback
theorem](../logic_branch/) supplies one word making the requested choices.
[Gate.writeback](../../../Rule30/BobbinLogicGate.lean) proves the
four-sweep transfer.

There is also a small explicit construction. Start with `2203144314`.
It writes output 0 for every pair. Append the following words in the
order shown, repeating each as often as its desired output digit.

| Pair | Adjustment |
| --- | --- |
| 00 | `11411` |
| 01 | `400001111` |
| 10 | `000200` |
| 11 | `002000` |

Each adjustment adds one to a single final exit. All three earlier
exits and the other three requests are unchanged. The resulting
controller has at most 114 highs. [Gate.program.correct](../../../Rule30/BobbinLogicGateBasis.lean)
proves the construction without enumerating 625 separate cases.

## A 64-bit NAND

[Gate.nandTape](../../../Rule30/BobbinLogicGateSource.lean) uses the
shorter word `00223311440`. Only bits 61 and 63 vary. The command dates
below are zero-based and measured by direct replay.

| a | b | Fourth sweep ends | Last high executed | Phase | Appendant |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 208 | 246 | 1 | `00100` |
| 0 | 1 | 214 | 266 | 1 | `00100` |
| 1 | 0 | 209 | 256 | 1 | `00100` |
| 1 | 1 | 215 | 260 | 0 | `10000` |

The ordinary run uses no edits. As a diagnostic, clear just the new
high in the `00100` emitted by `b=1` after sweep one. Leave every bit
position and the cursor intact. [Gate.fresh](../../../Rule30/BobbinLogicGateFresh.lean)
proves that the remaining three sweeps yield the same FIFO result as
`b=0`. On NAND input 11 this changes the selected phase from 0 to 1.

## Reproduce

    python -m research.bobbin.logic_gate.bobbin_logic_gate 1110
    python -m research.bobbin.logic_gate.bobbin_logic_gate 1110 --basis
    python -m unittest tests.python.bobbin.test_bobbin_logic_gate
    lake build Rule30.BobbinLogicGateFresh

The four output digits are listed in the order 00, 01, 10, 11.
The default compiler searches forward and backward on the four
cursor histories simultaneously. Its 625 controllers contain 7 to
12 highs. The tests independently tick the original binary source
through each selected command.
