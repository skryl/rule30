# Seven transitions on a growing binary word

The [interior head](PrimeSwitchStrip.md) has a complete instruction
table. Start whenever the active interval begins with `00`. The
next such state occurs in **two, three or four ticks**, for every
finite continuation. Each instruction selects one of seven local
word transformations. These transformations together define one
injective step. Its inverse needs no record of previous choices.

## The whole machine

Write the active interval as `00` followed by the data word `v`.
Call its first eight data bits `ab ef gh ij`, filling with zeros
if the word ends earlier. Use the first matching row.

| Current data | Ticks d | Settled pairs p | Change in data width |
|---|---:|---:|---:|
| First pair nonzero | 2 | 0 | +2 |
| `001` | 3 | 1 | +1 |
| `0000` | 2 | 1 | 0 |
| `0001` and `g AND (h OR i)` | 3 | 2 | −1 |
| `0001001` | 3 | 3 | −3 |
| `00010001` | 4 | 4 | −4 |
| All remaining cases | 4 | 3 | −2 |

To evaluate a row, extend the data by zeros on both sides, apply
Rule 30 for `d` ticks, and take the interval starting at offset `2p`
with length
`len(v) + d − 2p`. The new data again follows a `00` header.
This calculation gives a local formula for the output of the actual
orbit. No one clears or reinstalls the physical row.

* [Head.Hit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHead.lean),
  [Head.follow](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadMove.lean)
  and [Head.first](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadSelect.lean)
  prove the first return and exact displacement.
* [Head.restored and delimiter](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadWord.lean)
  give the inverse and preserve a final high bit.
  [Head.eight, shifted and remote](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadLocal.lean)
  prove the local formula. After selection, output bit `r` uses only
  old indices between `r−2` and `r+12`. Flipping the eighth data bit
  in `00010000` selects a different instruction with any common suffix.
* [Head.back, bounds, strict, ledger, run and complete](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadRun.lean)
  count every visit exactly once. The inverse recovers the starting
  word from a later word and the instruction count alone.

## A computed decision at the next step

Take the data prefix `10 efg` and any remaining word. The first step
adds two cells and writes the prefix `00 S`, where
`S = e OR NOT (f OR g)`. The next step reads this new value.

| Written S | Previous f | Next change in data width |
|---|---|---:|
| 1 | Either | +1 |
| 0 | 1 | 0 |
| 0 | 0 | Negative |

[Head.handoff, independent and forever](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadFeed.lean)
prove this for independently variable operands and an arbitrary suffix.
The same operation repeats at arbitrarily late instructions with
arbitrarily large data width. The theorem does not require a prepared
sequence of decisions.

## Infinite execution

Use the [four-tick count launch](PrimeSwitchStrip.md#loading-the-count-on-the-growing-orbit).
After four physical ticks the data word is a counter. Its header test
recognizes zero and the machine decrements a positive count in one
instruction. On the same orbit, the data width eventually exceeds
every fixed bound.
[Head.test, decrease, installed, growing and recurring](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripHeadPhysical.lean)
prove these statements.

The table has a fixed instruction set. We still need an encoding of
a universal program that maintains the intended meanings of its
registers through these seven updates. Reversing a whole word for
verification gives no automatic reload of a chosen counter.

## Independent checks

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_head 1024 --bit 1
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_head.py)
computes the selected kernels on binary integers and compares them
with ordinary physical rows. With one block pair, pin 1 and payload
`10100`, AVX-512 replay saw all seven branches in 1,024 instructions.
At tick 2,282 there were 426 settled pairs and 1,470 data bits.
The inverse recovered the entire starting word. The observed counts
for width changes −4 through +2 were 1, 13, 13, 4, 146, 185 and 662.
These are finite observations. The
[tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_head.py)
also cover every data word through length eleven.
