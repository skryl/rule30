# The erased bit has a second address

Start with the [119-cell conditional store](WINDOW.md). Set site 122
high. Only Q at site 30 and R at 118 can vary. [Freeing site 122](GATE.md)
gives a third input and a recurring NAND. A low Q still erases
all trace of R at and west of site 73 at tick 45. Yet R survives on
a different path, and **both choices give the original R at exactly
the same later times**.

Here ray j means the moving site j−t. Compare two runs with the same
Q and opposite R. At every tick from 310,000 onward, scan from the
west. The first disagreement is exactly

| Q | First differing ray | Site at tick 310,016 | Raw reading there |
|---|---:|---:|---|
| 0 | 214,124 | −95,892 | R |
| 1 | 118 | −309,898 | R |

The first disagreement stays on that ray at every subsequent tick.
At every time 310,016 + 32k, ray 30 reads Q and the selected ray
reads R. This includes every nonnegative k. Other differences can
lie farther east. No probe or correction is applied during the run.

## Reproduce the initial row

At sites j ≤ 0, use bit j mod 28 of `0xc5b27e`, with bit zero the
low bit. At sites 1 through 122 put the bits of the following integer,
low bit first. Leave sites beyond 122 blank.

```text
0x42fd60f56377f6daf2ecc4c022a0a2 + Q × 2^29 + R × 2^117 + 2^121
```

## Why the result lasts forever

1. The [near calculation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHuge.lean)
   uses only rays at or below 118. Setting site 122 leaves their
   evolution unchanged. For Q high, ray 118 distinguishes the data
   forever and reads R every 16 ticks.
2. For Q low, write X and Y for the two runs with R low and high.
   At tick 310,000 their entire western prefixes through 214,123
   agree. That prefix in X recurs 16 ticks later. The last bit at
   214,124 in X is 1, 0, 1 at offsets 0, 16, 32. In Y it starts
   at 0 at offset zero.
3. In this frame a cell reads its own old value and the two values
   immediately to its west. Hence the prefix of Y through 214,124
   follows X with a 16-tick shift. Both prefixes repeat every 32
   ticks. If the first differing bits ever agreed, the whole prefix
   would agree forever, contradicting the next return. The
   [return argument](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkHugeAddress.lean)
   proves this even between scheduled readings.

The [packed machine](../../../Rule30/CouplerStripeBankForkBits.lean)
tracks 214,124 positive rays. [Packing](../../../Rule30/CouplerStripeBankForkPacking.lean)
and [transport](../../../Rule30/CouplerStripeBankForkTransport.lean)
justify each step with the actual infinite western background.
[Lean](../../../Rule30/CouplerStripeBankForkCompute.lean) checks
the equality for each chunk of each 310,000-tick run by kernel
reduction. The [physical interpretation](../../../Rule30/CouplerStripeBankForkPhysical.lean)
and [final theorems](../../../Rule30/CouplerStripeBankForkResult.lean)
discharge the finite certificate and give the unbounded result.

```sh
lake build Rule30.CouplerStripeBankForkResult
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_huge
```

The [independent replay](../../bobbin/logic_return/bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_huge.py)
also tries other placements. Those comparisons concern sampled
prefixes only.

## What this makes possible

The controller and the stored data survive together. A receiver
can use the same read clock in either case. We still need a physical
operation that consumes the selected value and uses it to choose the
next address repeatedly over a growing store. A choice of two fixed
rays alone cannot supply that capability.
