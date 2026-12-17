# A generated register copy controls the next calculation

Use the [stationary relay](../lamp_relay/README.md) at distance
parameter zero. Both layouts put their raw input cells at sites 921
and 923. Both run freely after initialization. The same 23-cell
word at sites −17 through 5 is the detector throughout.

    10111111011101010111001

## A half adder in one orbit

Choose transmitter 15. All four pairs of operands select the same
station. Write A and B for the two raw bits, R for their OR, S for
their XOR and C for their AND. The final letters of the input list
can be any finite suffix.

| Tick | Physical event |
| --- | --- |
| 4319 | Site 4 holds R. |
| 4320 | NAND takes inputs ¬R and 1. |
| 4327 | Sites 1, 2 and 4 all hold R. |
| 4343 | Site 3 holds ¬R. Site 5 holds ¬C. The detector reports S. |
| 4344 | NAND takes inputs R and S. |
| 4351 | Both register copies hold ¬S. The detector reports ¬S. |
| 4359 | Both register copies hold S. |
| 4423 | Sites 1 through 5 hold R, R, 0, S, ¬S. The detector reports C. |
| 4431 | Both register copies hold ¬C. |

Thus a single detector supplies both the sum and the carry. The
two reading dates matter. Other hits are possible, and on this
constant-pulse layout the detector keeps reporting indefinitely.

To test the use of R, start a separate run from the row at 4327 and
set only site 1 to v. The second copy at site 2 and the data at
site 4 both remain R. Sixteen ticks later the detector reports
exactly when v is one and C is zero. In particular, on each of
the three no-carry inputs, reversing just this generated copy
reverses the sum report. With v equal to R the comparison agrees
with the untouched run everywhere.

This establishes a physical connection from the OR write to the sum.
The observed reappearance of R and S at 4423 makes the carry test
explicit. The equality of their values alone does not establish a
particular route from their earlier occurrences.

## Two decisions under the same accepted answer

Choose transmitter 14, set A to one and let B vary. The initial
rows differ only at site 923. Both select the same true station.
The first reports are as follows.

| B | All detector hits through 4359 |
| --- | --- |
| 0 | 4287, 4319, 4351 |
| 1 | 4287, 4343 |

Site 20 holds B at 4274. At 4319 site 4 holds B, and at 4320
the command at site 5 is ¬B. At 4327 sites 1, 2 and 4 all hold B.
The next instruction after 4320 begins at 4328 when B is one and
4336 when B is zero. At 4344 both NAND inputs are B. Both register
copies then hold ¬B at 4351, B at 4359 and one at 4367.

Separate single-site comparisons resolve the causal roles.

1. Set site 20 at 4274 to s. The untouched continuation from here
   writes s to both register copies and site 4 at 4327.
2. From that row set only site 1 to v, retaining s at sites 2 and 4.
   At 4344 the two NAND inputs are v. At 4359 sites 1, 2 and 3
   contain v, v and s AND v. The detector fires there exactly for
   v one and s zero. Both copies at 4367 hold ¬v OR s.

All eight combinations of B, s and v are checked. Only s = v = B
describes the original orbit in this comparison family. The
off-diagonal truth table describes interventions and makes no
claim of independent operands on the unedited register copies.

## When can the arbitrary suffix matter?

For every relay distance n, the receiver handoff word has at least
965+13n leading sites independent of the appended suffix. The
eastern edge of a protected strip of the transmitter tile retreats
fifteen sites per 28 ticks. When the last known site is high, its
next value is independent of the unknown neighbour. Tracking this
edge for 28(76+n) ticks and then using the ordinary light cone gives
the bound. In particular suffix changes cannot affect the literal
detector through 5223+83n or the overwrite detector through 5216+83n.
The remote operands are inside the transmitter, well before this
suffix. Their effects at the earlier dates above are compatible
with the bound.

## Verification

Import [LampEchoAdder](../../../Rule30/LampEchoAdder.lean). The
namespace is `Rule30.Quick.LampEcho`. The kernel verifies the
initial tiled words, both receiver runs and every comparison,
including the clock checks needed to recover the entire row.

| Theorem | Result |
| --- | --- |
| `Adder.halfAdder`, `Adder.sum`, `Adder.positiveSum`, `Adder.carry` | Both arithmetic outputs and their physical sites |
| `Adder.controls`, `Adder.written`, `Adder.only`, `Adder.second`, `Adder.depends` | The OR write and the influence of its first copy |
| `initial`, `untouched`, `calendar` | The one-cell difference, unedited operation and full early report sequence |
| `comparison`, `echo` | All eight separate settings and the joint gate |
| `independent`, `sameLow`, `sameHigh` | Suffix independence at arbitrary distance |

The replay evolves complete past cones, with any comparison setting
applied only on its own trajectory. The suffix is a packed natural
number. One denotes the empty terminated suffix.

    python3 -m research.general.lamp_echo.lamp_echo
    python3 -m research.general.lamp_echo.lamp_echo --suffix 0x15ba321
    python3 -m unittest tests.python.general.test_lamp_echo
