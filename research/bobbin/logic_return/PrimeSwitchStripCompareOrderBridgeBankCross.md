# A common route for independently loaded registers

Any two [bank taps](PrimeSwitchStripCompareOrderBridgeBank.md)
whose addresses have the same parity admit a common physical
transfer. Fix all earlier and intervening input bits except the
selected sender. All four combinations of the live sender and old
target can then use **the same dates, addresses and XOR mask**.
This holds for arbitrarily distant pairs. A later instantaneous
sample of all tap bits recovers every initial operand.

## Three literal registers

The [native experiment](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross.py)
loads all eight assignments to these three sites at tick 105.

| Operand | Ray | Physical site at load |
|---|---:|---:|
| A | 30 | −75 |
| B | 118 | 13 |
| E | 214124 | 214019 |

A and B use a prepared lower word. For each such preparation,
changing the initial cell at site 214084 alone selects E. The
entire exterior beyond the finite patch is fixed.

After four ordinary ticks the very same three rays contain

```text
A′ = NOT A
B′ = B XOR NOT A
E′ = E XOR NAND(A,B)
```

Sampling every four ticks walks through all eight assignments and
returns to the initial one after 32 ticks. The next two examples
use A and B independently to control actual longer transfers.

| Sender | Other initial bit | Launch | Arrival at ray 214122 | Flight mask |
|---|---:|---:|---:|---:|
| A | B = 0 | 106 | 107152 | 0 |
| A | B = 1 | 105 | 107151 | 1 |
| B | A = 0 | 107 | 107109 | 0 |
| B | A = 1 | 105 | 107107 | 0 |

The receiving control equals the live sender at launch XOR the
mask. One tick after arrival, ray 214124 holds the old target XOR
that control. The 16-tick repeat gives the same control with the
opposite old target. Each row of the table has four independent
initializations. A ray j at tick t denotes physical site j−t.

The literal third address, concrete four-tick map and dates are
finite checks. The generator propagates 16-bit temporal words
by four doublings per ray, stopping at the first permanent zero.
The test verifies the one-step temporal equation separately at
every intervening site. It then replays the finite input rows from
tick zero on the ordinary spatial light cone.

## Infinite statements

* [Projection.simultaneous](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankProjection.lean)
  expresses each current tap as its loaded bit XOR a correction
  depending only on the elapsed time, loading time and lower
  assigned bits. Every lower tap follows the same law as if it
  were the highest initialized register.
* [Cross.separates](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCross.lean)
  compares two assignments differing at a single lower rank.
  That bit remains complementary at every later time. The
  receiving decisions must therefore differ in every sufficiently
  long interval, by reversal from the guard and control.
* [Cross.firstChoice and Cross.writeControl](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossSchedule.lean)
  select the first such difference after allowing for the flight.
  This finite calculation uses the two possible lower labels and
  the other assigned bits. It has no dependence on which input
  arrives, or the current target value.
* [Cross.common and Cross.next](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossContact.lean)
  realize the four cases at a common time. The
  [path proof](PrimeSwitchStripCompareOrderBridgeBankRail.md)
  isolates the sending bit at departure. The receiving control,
  guard and old value are actual cells. Each fixed input repeats
  the same operation forever on alternating old targets.
* [Cross.recover and Cross.requested](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossDecode.lean)
  invert the triangular correction one tap at a time. The input
  can be recovered from all the current taps at any known time.
  Conversely, a finite preparation can realize an arbitrary
  requested tap word at a specified elapsed time.
* [Cross.arbitrary](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossPhysical.lean)
  chooses pairs beyond any rank and flight bound. The receiving
  bit may come from a deep literal or a comparison of two counts.
  The same four-case result applies to either source.

The shared program is for one selected link. Altering a lower
logical operand can change many cells of the preparation. Decoding
an entire snapshot is an external operation. A physical controller
that can select an unbounded sequence of different reads and writes
while preserving access to the remaining word is still missing.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankCrossPhysical
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross
```
