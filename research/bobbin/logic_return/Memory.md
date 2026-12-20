# A live binary register on the five-rule source

Two independently supplied inputs fit around three controller words.
The first register holds an arbitrary binary word. The second holds
a number in unary. Each 50-sweep instruction consumes one base-five
digit b of that number, restricted to 0 or 1. Every letter in the
first register undergoes the selected substitution. All three
controller words also switch to the selected continuation.

| Digit b | Replace 0 with | Replace 1 with | New counts of 0 and 1, starting from (u,v) |
| --- | --- | --- | --- |
| 0 | 01 | 0 | (u + v, u) |
| 1 | 1 | 10 | (v, u + v) |

[Memory.update](../../../Rule30/BobbinLogicReturnWord.lean) proves
the whole queue equality for every word, continuation pair and
nonnegative remainder m of the second register. Each letter is
represented by a single high at residue 0 or 2. Its descendants
preserve the entering cursor on each sweep, so these substitutions
work in any order. The second register uses 5m + b high residues
at phase 0 and leaves m behind. A [sweep](CM2.md) consumes the bits
present at its start.

## What survives a sequence of instructions

Fix a budget k. Each step selects the same next controller on both
branches, making the controller independent of the decisions. The
data determine all replacements. For example, start with 01 and a
second register of length 26. Its low base-five digits are 1, 0, 1.

| Sweeps | Binary register | Remaining unary length | Letter counts |
| --- | --- | --- | --- |
| 0 | 01 | 26 | (1,1) |
| 50 | 110 | 5 | (1,2) |
| 100 | 0001 | 1 | (3,1) |
| 150 | 11110 | 0 | (1,4) |

The count pair distinguishes **all finite decision histories** from
this starting word. Both counts stay positive. The larger count
identifies the last decision. One subtraction and a swap recover
the previous counts. Equality occurs only at the start.
[Memory.whole and injective](../../../Rule30/BobbinLogicReturnHistory.lean)
prove the repeated execution and uniqueness. These arithmetic facts
give an external way to decode the history.

The source can also read part of the result on its own.
The terminal controller marks the first register's ones as residue 3.
Each of those markers advances the cursor once. A separate high
survives at the head. At sweep 50k + 3 the actual next command
consumes this high and appends rule q, where q is the final number
of ones modulo five. In the example q = 4, so the new bits are
`00110`. [Memory.issued](../../../Rule30/BobbinLogicReturnLive.lean)
proves that command on the *same original binary tape* for every k.
The theorem concerns the five-rule source. It gives neither a
full decoder for the pair nor a physical Rule 30 alarm.

## Reading a selected population as a counter

A second operation uses blocks of five equal residues per input bit.
The low digit b of the second register chooses **which letter to count**.
In 50 sweeps each matching block yields five zeros and the others
disappear. In 100 sweeps the first register holds one zero for each
match and the second holds m. If the selected count is 5n + d for
d equal to 0 or 1, one more instruction reads d. At sweep 150 a
continuation indexed by (b,d) surrounds the live counts n and m.
The [reread and binary proofs](../../../Rule30/BobbinLogicReturnSelect.lean)
work for any four continuations. For counts H(j) from the
[two-counter construction](CM2.md), this tests and conditionally
decrements the selected counter.

For example `10101010101` contains five zeros and six ones.
Selecting zeros gives (b,d) = (0,0), selecting ones gives (1,1).
Both leave n = 1. Reading the population consumes this word.
The two operations above use different encodings. Combining them
into an indefinitely reusable read and write cycle remains open.

## Replay

The [binary simulator](bobbin_logic_return_word.py) shares repeated
substrings. It applies only the five binary rules after installation.
The three-decision example starts with 49,440,342,951,643,995 bits.
The marked high arrives at command 994,867,842,902,959,124, counting
from zero. Program size grows with the chosen budget.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_word --word 01 --bits 101
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_word
lake build Rule30.BobbinLogicReturnLive Rule30.BobbinLogicReturnSelect
```
