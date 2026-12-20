# Two divisions and a shared return

One controller can pop the first bit of an arbitrary finite stack in
the five-rule Bobbin source. Both bits lead to **the same data format
and the same write cursor after 24 sweeps**. A fixed 21-sweep transfer
restores the original format. The selected branch controls which
program appears alongside the data at both checkpoints.

The [earlier end controller](Ages.md) takes 81 sweeps and uses powers
of five. This one takes 45 sweeps and uses powers of 25. Its installation
grows faster with the input length. The sweep count alone does not
measure how many binary commands the queue executes.

## Where the branches meet

A high is a one in the binary queue, labeled by its command index
modulo five. Use these words of high residues.

| Name | Word |
| --- | --- |
| U, at the start and finish | `313231323323` |
| Zero branch intermediate | `013403` |
| One branch intermediate | `030304` |
| Z, after the branches meet | `3040134121012412321134023` |

Represent a zero by the digit 2 and a one by 1. With n the value of
the remaining stack, a leading bit b gives 25n + digit(b) copies
of U. Place a single controller at the end and start at cursor 1.

```text
                         22 sweeps            2 sweeps     21 sweeps
zero     U² (U²⁵)ⁿ     →  3 (013403)⁵ⁿ   ┐
                                        ├─→     Zⁿ       →    Uⁿ
one       U (U²⁵)ⁿ     →    (030304)⁵ⁿ   ┘
```

The 3 at the left of the upper branch is one silent high. It advances
the write cursor and leaves no descendants. The [two division
proofs](../../../Rule30/BobbinLogicReturnCallsBase25.lean) check each group
of five separately. Both group operations restore their entering
phase histories. This lets the controller act on the entire remaining
stack with no width parameter.

## How the bit selects the next program

During the first six sweeps the controller receives phases `024014`
on zero and `334412` on one. A [set of ten packets](../../../Rule30/BobbinLogicReturnCallsBase25Gate.lean)
can print any one of the five high residues in either case. Each
packet disappears in the other case and leaves the entering phases
unchanged in both. Concatenation lets the same controller supply
any two finite output words. A final adapter restores the required
exit phases.

One possible pair of outputs leaves the remaining stack unchanged on
zero and appends a fixed word on one. This append requires the input
length to place the word correctly. The [source proof](../../../Rule30/BobbinLogicReturnCallsBase25Queue.lean)
checks both checkpoints on the original binary update, including
the cursor and the selected continuation.

## Replay

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_base25 --input 10110 --merge-only
python -m research.bobbin.logic_return.bobbin_logic_return_base25 --input 00110 --merge-only
python -m research.bobbin.logic_return.bobbin_logic_return_base25 --input 10110 --append 011
python -m research.bobbin.logic_return.bobbin_logic_return_base25 --input 00110 --append 011
python -m unittest tests.python.bobbin.test_bobbin_logic_return_base25
lake build Rule30.BobbinLogicReturnCallsBase25Queue
```

| Program | Input | Sweeps | Output | Copies | Binary commands |
| --- | --- | ---: | --- | ---: | ---: |
| Stop at merge | 10110 | 24 | 0110 | 31,902 Z | 311,707,333 |
| Stop at merge | 00110 | 24 | 0110 | 31,902 Z | 356,254,722 |
| Append 011 on one | 10110 | 45 | 0110011 | 254,719,402 U | 122,708,810,928,536 |
| Append 011 on one | 00110 | 45 | 0110 | 31,902 U | 70,064,948,830,796 |

The [replay](bobbin_logic_return_base25.py) checks every output
high using a graph of repeated binary substrings. Stopping at merge
uses an initial program that leaves no extra program word at that
checkpoint. The full program has already prepared the next 21 sweeps.

## What still needs to return

The common phase history after the merge is
`041302044410131410441`. A reusable controller can be sought as two
shorter transitions. The first must select a successor at the merge
while producing the correct exit phases on both arms. The second
receives that fixed history and must leave the controller needed at
the next pop. The 21-sweep transfer automatically restores the data.
The supplied controller still consumes prepared program words.
Unbounded control regeneration, an autonomous append position and
a physical Rule 30 halt signal for a universal source remain open.
