# A fresh XOR selects a latch and a 43,731-tick transmission

The [first target above ray 400](PrimeSwitchStripCompareOrderBridgeBankForkTripleFan.md)
is now certified in Lean. Ray 87867 receives a nonlinear gate on
three independent phase bits of a single finite program. All eight
inputs use the same three launch sites and the same times. The two
blank backgrounds and all updates are ordinary Rule 30.

Let A, B and Z be the inputs. Starting from the bits of 0x2473
at sites zero and above, use the row at time
4·A + 8·(1−B) + 16·Z in moving coordinates. Each input contributes
a separate phase shift. The resulting initial row vanishes outside
sites 0 through 69. Its bits are an encoding of the inputs, with
several cells changing when one logical bit changes.

## First visit

At tick t ray j is cell j−t. The table follows the physical data.

| Tick | Ray | Event |
|---:|---:|---|
| 176582 | 32 | A departs |
| 176765 | 398 | A arrives, with zero net path mask |
| 176765 | 400 | Old value is NOT B |
| 176766 | 400 | Write M = A XOR NOT B |
| 176767 | 403 | Old latch is A AND NOT B |
| 176768 | 403 | M selects clear or invert, giving M |
| 176769 | 403 | B selects clear or invert, giving NOT A AND B |
| 176770 | 403 | B selects again, giving A AND B |
| 176771 | 405 | The complement of A AND B departs |
| 220501 | 87865 | The complement arrives, with zero net path mask from 405 |
| 220501 | 87867 | Old target is NOT Z |
| 220502 | 87867 | New target is Z XOR (A AND B) |

The mode bit in register 400 at tick 176766 controls the actual
latch update two ticks later. Each later instruction acts on the
preceding result. The transmission from 403 has mask one, with
the unique net inversion accounted for at its first hop. The
remaining 43,730 steps have mask zero in aggregate.

At visit k add 16k ticks everywhere. The two old and new target
values both complement on odd visits. All three modes and all
latch values stay the same. Separate sensitivity claims allow a
diagnostic flip at launch with the eastern side held fixed. None
of these flips occurs in the eight ordinary computations.

[First transmission](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFirst.lean) ·
[Three actual instructions](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanLatch.lean) ·
[Both flights and exactGate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanDirect.lean)

## Verification

For the reference input the proof checks all 176,768 initial ticks
through ray 87867. The Lean kernel checks each segment of at most
1,024 ticks by reduction on packed integers. After each segment,
higher positions can be discarded by the one-way dependence of
the rays. The prefix through 87866 returns after 16 ticks. The
next cell flips and the enlarged prefix returns after 32. This
certifies the address selected by the general rank search.
The remaining four phase cases follow from the prefix returns
and the separately controlled 16-tick shift.

[Truncation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanPacked.lean) ·
[Checked equalities](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCheck.lean) ·
[Kernel checkpoints](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanOrbit.lean) ·
[Exact address](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanAddress.lean) ·
[Independent prior bit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSignal.lean)

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_direct.py)
checks every physical path sample on all eight initial rows.

```bash
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_direct
```

This implements the target-bit action of a Toffoli gate. The input
bits are phases. No claim is made that two stationary literal input
pins remain unchanged. Feeding this result into further operations
with freely chosen operands and preserving a usable representation
of the rest of memory remain separate problems.
