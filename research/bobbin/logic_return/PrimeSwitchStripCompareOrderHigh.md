# A controlled write to a generated third digit

The [two-bit comparison register](PrimeSwitchStripCompareOrderLatch.md)
always acquires a third literal digit. At depths 1, 16 and 111 from the
moving lead the three bits Q, S and R count modulo eight. Beginning
at cycle 115, every five ordinary ticks give

```text
Q' = NOT Q
S' = S XOR Q
R' = R XOR (Q AND S)
```

The previously proved write to S now supplies the next control for
a write **95 positions farther east**. Both bits of the controller
and the old target participate. The digit locations move three physical
sites west in five ticks, so this happens inside the light cone.

## Two comparisons choose the write

Give the first register a zero, compare A with B, then write with
counts C, D and target zero. Let S be the independent setting of
the second register. At every cycle 116+4n the high digit changes by

```text
R' = R XOR ([A ≤ B] AND [D < C] AND S)
```

[High.live and High.control](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighDrive.lean)
hold for all four nonnegative counts. [High.half and High.either](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighUse.lean)
show that the old R takes **both values** on any two consecutive
visits to this control phase. No preparation selects the old target.

Take C = 2, D = 1 and S = 1. Here are the corresponding native samples.
The first target is at physical site −586 at tick 961. The second is
at site −589 at tick 966.

| A | B | Q,S,R before | Q,S,R after | Write to R |
|---:|---:|---|---|---|
| 1 | 2 | 1,1,1 | 0,0,0 | Flip |
| 2 | 1 | 0,1,1 | 1,1,1 | Hold |

## How the third digit appears

At the first cycle when the low pair is 0,0, the earlier result fixes
the first 17 sites. This happens within three cycles. After 108 more
cycles the first 108 sites are determined irrespective of the original
eastern continuation. Call this the field. The proof only uses the known
prefix at each stage. When a few extra bits are needed, it checks
**all** possible values at that time, never writing to the row.

The next five sites, 109 through 113, supply values a,b,c,d,e.
Four cycles later the low pair returns to 0,0 and R is

| Condition | Loaded R |
|---|---|
| b ≠ c | NOT a |
| b = c = 0 | a OR NOT d |
| b = c = 1 | NOT a OR d OR e |

[High.carried and dropped](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHigh.lean)
give the kernel-checked packed evolution.
[High.certify](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighForce.lean)
allows an exhaustive split on free sites.
[High.grow](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighGrow.lean)
checks the entire chain from 17 to 108, using at most five free bits
per split. [High.generated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighAlign.lean)
aligns this computation on every earlier program.
[High.evaluate and returned](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighGate.lean)
certify the five-input load and [High.repeated](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighCycle.lean)
closes the eight-state cycle using prefixes of 114 or 115 sites.

## A direct test of the inward read

The field can also be initialized directly. In this separate encoding
all five gate operands are literal and independent. Use the terminal
lead and period-fourteen west of site 1. Sites 1 through 108 are the
low-to-high bits of `0xa2967e92a138579de32d7354af6`. Write the five
bits in increasing site order and leave the rest blank.

With a,b,c,d = 1,1,1,0 the value at site 113 determines the new high
digit. At tick 5 site 108 holds NOT e. At tick 20 site 99 holds e.
These are both depth 111 in the moving frame. The original value at
that depth was 1 for both choices. [High.readBack and High.allFive](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighPins.lean)
use no edits after initialization. The five data bits in the earlier
program encoding are generated and need not vary independently.

## Replay and limits

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_high
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_high
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_high.py)
checks both the literal input table and the generated field and counter.
The [deeper repeated writes](PrimeSwitchStripCompareOrderWake.md)
still occur at arbitrarily large depths with identical three-bit phase,
by [High.beyond and High.always](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighBeyond.lean).
The inward read proven here covers two positions relative to the lead.
Extending such reads to unbounded distances and returning the result
to the low controller remain open.
