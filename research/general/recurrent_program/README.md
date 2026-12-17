# A growing archive of gates that can run again

A Rule 30 gate computes NAND of two raw input bits. Its output
selects one of two programmed bits. The selected bit becomes the next
gate output. This process runs on one initial row. Every gate can
affect the next one, with no changes to the row during execution.

A slower schedule keeps a growing archive. At checkpoint n there are
**n+1 disjoint records on the same row**. Each presents its command,
recomputes its selector and performs its conditional write again.
Changing a single computed selector during the original execution can
change every later record while leaving every earlier record intact.

[Program proof](../../../Rule30/RecurrentProgram.lean) ·
[Simultaneous reads](../../../Rule30/RecurrentBoard.lean) ·
[Parallel execution](../../../Rule30/RecurrentParallel.lean) ·
[One edit and its entire archived effect](../../../Rule30/RecurrentStamp.lean) ·
[Replay the short schedule](recurrent_program.py)

## Running a program

```sh
python3 -m research recurrent_program 11 10 01 10 11 00
python3 -m research recurrent_program 11 10 01 10 11 00 --edit 0
```

Each command lists two bits. The first is selected by a zero and
the second by a one. The example starts with input 11, hence the
first gate outputs zero. The comparison changes just this output at
tick 420. The choice `11` sends both runs back to the same state.

| Issue | Command | Ordinary output | Comparison output |
| ---: | :---: | :---: | :---: |
| 0 | 10 | 0 | 1 |
| 1 | 01 | 1 | 0 |
| 2 | 10 | 1 | 0 |
| 3 | 11 | 0 | 1 |
| 4 | 00 | 1 | 1 |
| 5 | 01 | 0 | 0 |
| 6 | 01 | 0 | 0 |

After the written program the background supplies `01` indefinitely.
In particular, a program made of `01` and `10` computes running parity.
One changed selector then reverses every later selector. A command of
`00` or `11` ends this dependence, with the next selector fixed.

## Physical inputs and outputs

Only sites 21 and 32 vary with the NAND inputs. The program is
prepared in the negative sites independently of these bits. The fixed
left period has length 12,238 and the right tail is blank. At the
start of each issue choose the following origin and tick.

| Schedule | Tick | Physical origin |
| --- | ---: | ---: |
| Short, issue i | 416 + 520i | −192 − 240i |
| Archive, issue i | 416 + 13E(i) | −192 − 6E(i) |

At offsets −13 and −11 read the two programmed bits. Three ticks
later the cells at offsets 71, 72 and 73 hold `1 0 C`. One tick
later the site at offset 72 computes G = NOT C. For the first issue
C is the AND of the initial two bits.

The next value of G appears 520 ticks later at offset −168 from the
same origin. The physical update in [RecurrentSwitch](../../../Rule30/RecurrentSwitch.lean)
is checked with either value of the output at offset 72. Complementing
just that cell in a comparison switches the selection, including when
the two command bits agree. All unused commands to the left survive.

The four possible commands are actual 19-site prefixes, with the
lowest site in the low bit.

| Selection pair | Packed command |
| :---: | ---: |
| 00 | 2721 |
| 01 | 280326 |
| 10 | 384591 |
| 11 | 858 |

The next 39 turns use the background command `01`. Each turn takes
13 ticks. The sender then has a complete legal packet again. Delaying
the next issue by any multiple of eight turns preserves this value.
[RecurrentTape](../../../Rule30/RecurrentTape.lean) proves that each finite
program can be prepared on the same periodic tail. The proof uses
thirteen occurrences of `010` in successive rows to show that the
inverse computation synchronizes with that tail.

## The growing archive

Define E(0) = 0. The schedule uses the recurrence

    E(i+1) = E(i) + 32 × 2^(1800 + 38 E(i)).

This bound is deliberately very large. The replay uses the short
schedule. Even the first archive wait exceeds 2^1800 turns.

At checkpoint n the physical row is sampled at tick 416 + 13E(n).
For i from 0 through n, use the same local offsets as above with
origin

    −192 + 13E(n) − 19E(i).

Thus each archived address is fixed in coordinates moving right by
one site per tick. The newest one is still the active instruction.
On this one row all n+1 pairs of command bits are readable together.
Four ticks later all n+1 selectors G(i) are visible together. At
tick 524 relative to the checkpoint each responding gate displays
G(i+1). The proof allows independently complementing any subset of
these simultaneous selector outputs. Each response then selects
using its own altered selector. No other marked address affects it.

The reason the records remain available is the triangular Rule 30
update in coordinates moving right. Any finite suffix ending in
the blank tail returns after a power-of-two wait. E increases far
enough at each step to restore all the preceding recorded regions
and their local command context. The active packet simultaneously
advances and makes a new record farther left. The program length
and the input patch stay fixed as the number of records grows.

## A single edit can change an entire suffix

The result above about parallel tests at a checkpoint has a separate
counterpart during the original execution. Change the single gate
output G(i) at its original issue. Let the row evolve unaided.
At every later checkpoint the earlier records match. The changed
record is complemented. A later record j is complemented exactly
when every command from i through j−1 is copy or invert. Equivalently,
the Boolean derivative of that composition is one. This follows
from [RecurrentCascade](../../../Rule30/RecurrentCascade.lean) and the
preservation argument in [RecurrentStamp](../../../Rule30/RecurrentStamp.lean).

[RecurrentWords](../../../Rule30/RecurrentWords.lean) realizes any finite binary
word as simultaneous selector values, using only copy and invert.
The NAND inputs set its first bit. Each command specifies whether
two consecutive bits differ. For this encoding, the one edit changes
precisely the suffix beginning at the chosen index.

## What still limits the computation

The program is finite. It chooses how the current bit is used.
After the program, the active selector keeps its last value while
additional records appear. Earlier records can rerun their local
operations, but the construction gives no mechanism for the advancing
head to choose an arbitrary old record and use it as the next address.
The growing number of recorded gates does not establish unbounded
programmable computation or a fixed-site halt detector.

## A second receiver on the two-input circuit

[RecurrentDirect](../../../Rule30/RecurrentDirect.lean) follows the
[other two-register layout](../recurrent/README.md) farther into the same run.
At tick 6920, site −3120 sends G. At tick 8640, site −2596 has
exactly G. The OR of sites −2595 and −2594 holds H. Changing the
sending output alone changes just the G operand of this receiving
gate. It writes G XOR H at site −2595 on tick 8641.

The next gate's command and stored operand appear 52 ticks after the
first receiving triple, 24 sites to its left. They are NOT G and
G XOR H. If G = 1, changing only the receiving output at tick 8641
changes the next stored operand, preserving the command. If G = 0,
that edit has no effect on the next operands. These tests cover both
values of H and repeat at every issue.

```sh
python3 -m research recurrent_direct 10
python3 -m research recurrent_direct 10 --edit 0 --receiver
```
