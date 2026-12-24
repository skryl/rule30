# One initial pin reaches every register rank

One fixed pair of finite rows sends the same bit to an unbounded
sequence of physical destinations. The locations and dates agree
across both inputs. At each selected contact the two old target
values agree, the gate signals differ and the new value is the raw
initial bit. Every finite initial segment of this schedule repeats.

## Initial row

* At every site through zero use the period-28 [carrier](../../../Rule30/Carrier.lean).
* At sites 1 through 22 use the bits of `0x22a0a2`, low bit first.
* Set site 30 to the input bit. All other positive sites start at zero.

A ray j at tick t is physical site j−t. After four ticks the zero
input in ray coordinates exactly equals the one input, even in the
infinite exteriors. A high at 22 advances two ray indices per tick.
The prefix through 29 returns to the same phase. This whole-row
identity supplies a common clock for all destinations.

## How the schedule works

1. [Phase.shifted and Phase.loaded](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhase.lean)
   prove the phase identity and initialization of the first bank tap
   at tick five. [Phase.shared and Phase.unbounded](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseRanks.lean)
   give identical increasing register addresses on both runs.
2. [Phase.existsRise](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseRise.lean)
   compares a later bit with itself four ticks later. Their XOR
   repeats after one half-period of the later bit. It must change,
   since a permanent match of the incoming controls would force
   the earlier source values to agree. Each half-period therefore
   contains a transition from equality to disagreement.
3. [Phase.hit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseVisit.lean)
   identifies the actual control, old value, zero guard and update
   on both rows. The search reads the fixed zero input only.
   [Phase.copied](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseSchedule.lean)
   can wait one more half-period to complement the common old bit
   while keeping the same incoming controls. This selects the output
   polarity and gives an exact copy on the next tick.
4. [Phase.path and Phase.effective](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTrail.lean)
   trace a path of actual differences back to the initial pin. Every
   edge is sensitive in at least one of the two observed local
   contexts. A Boolean flip tests this local sensitivity only.
   For an even destination [Phase.flight](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseFlight.lean)
   additionally proves a right-moving maximum-speed transmission
   from ray 30. Its XOR mask is the same for all four combinations
   of transmitted bit and old value. Both inputs share the dates
   for each requested old value.
5. [Phase.tower, Phase.every and Phase.returned](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTower.lean)
   combine these operations. Register n gets a copy at `finish n`.
   The dates increase strictly. Every finite segment through rank n
   repeats with stride twice its final half-period, or 8 × 2ⁿ ticks.
   For an even destination the launch occurs after the previous
   copy is available.

## Native replay

The [experiment](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase.py)
checks the following concrete contacts for both possible pin values Q.
Each XOR control on the final destination is Q.

| Ray | Old | Scheduled contact | Replayed flight | New |
|---|---:|---:|---|---|
| 118 | 1 | 1075 | 168 to 211 | NOT Q |
| 118 | 0 | 1083 | 160 to 203 | Q |
| 214124 | 1 | 3640112 | 435018 to 542064 | NOT Q |
| 214124 | 0 | 3640128 | 435002 to 542048 | Q |

The literal copies occur at 1084 and 3640129. The second flight
also passes through a **fresh write**. In the last replay, ray 118
has old value one and receives NOT Q at 435045. At 435046 its new
value Q immediately departs for ray 214124. This second leg takes
107002 ticks. The sample windows check every step of both legs
from the unmodified initial rows.

The replay checks full positive prefixes for return at ticks
160, 168, 176 and at 435000, 435016, 435032 respectively. On the
half-period the final bit alone changes. The west is already
periodic and later rays cannot influence earlier ones. This allows
each scheduled flight to be replayed at an earlier congruent date.
The concrete third address, dates, masks and two-leg example are
finite evidence. The infinite proofs do not require those numbers.

## Limits

The two inputs are precisely four ticks apart in moving coordinates.
They carry one independent bit. The search selects observations
and never modifies the automaton. The shared schedule establishes
repeated fan-out. It gives no guarantee that every destination uses
the preceding register as its source, or that a later write can
return to a lower address. A controller selecting operations over
independently writable data remains open.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTower
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase
```
