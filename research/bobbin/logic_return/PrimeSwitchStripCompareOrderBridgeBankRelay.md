# A written register helps control the next write

A [two-register write](PrimeSwitchStripCompareOrderBridgeBankShield.md)
can feed a third register on the same Rule 30 orbit. Both current
bits matter to a single later decision, with one address and one
schedule for all four assignments. The third operation repeats
indefinitely. The construction works with a deep literal or the
comparison of two positive counts.

## Finite replay

Use the independent bit Q at ray 30 and a comparison result R at
ray 118. Swapping counts 2 and 1 changes R without changing the
receiving program. At tick 3977, Q controls an update at ray 118.
Call the resulting pair on rays 30 and 118 at tick 3978 A and B.

| Q, R at 2331 | A, B at 3978 | Control at 434493 | Ray 214124 at 434493 → 434494 |
|---|---|---|---|
| 0, 0 | 0, 1 | 1 | 1 → 0 |
| 0, 1 | 0, 0 | 0 | 1 → 1 |
| 1, 0 | 1, 1 | 0 | 0 → 0 |
| 1, 1 | 1, 0 | 1 | 0 → 1 |

At this phase the control is A XOR B. In all four runs, one more
step puts the original comparison result on ray 214124. A separate
direct test loads a literal pair at tick 105. At tick 430615 the
control is NOR of that pair. All four old targets are high, so this
write produces OR.

The dates, address 214124 and specific truth tables are finite
observations. The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay.py)
computes a period-16 temporal word for each successive ray. It finds
a permanent zero at 214123 and control word 0x0f61 just to its west,
using the low bit first from reference phase 936. To shorten the
test, it follows the first high available at each successive ray
and rounds the resulting bound up to a whole period. The independent
native light-cone replay checks 64 successive writes there. Every
ray j is sampled at physical site j−t at tick t.

## Infinite guarantees

* [Relay.same and Relay.canonical](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelay.lean)
  show that matching the carrier phase and the lower physical bits
  determines the entire settled prefix before the next tap.
* [Relay.lift and Relay.second](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayLift.lean)
  upgrade an installation whenever its receiving address is the
  next tap. This holds unconditionally from rank zero to rank one.
  By 1641 ticks after loading rank zero, the two live bits have
  exactly the format required for another operation. No observer
  reloads the machine.
* [Relay.next and Relay.twice](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayTurn.lean)
  work at every rank. Fix the earlier word and advance by the
  half-period of the lower of two successive taps. It complements.
  Two such advances complement the upper tap. This gives a cycle
  through all four pair assignments.
* [Relay.rotate and Relay.usesBoth](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayJoint.lean)
  select one decision that depends on **both** current bits.
  Start with a phase separating the upper bit at fixed lower bit.
  If this phase ignores the lower bit, advance by one quarter of
  the full cycle. The upper bit after that turn necessarily
  depends on both earlier bits. In each direction at least one
  fixed value of the other bit reveals a change.
* [Relay.use and Relay.comparedPair](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayUse.lean)
  realize the selected decision as the control of a recurring XOR
  write at one fixed downstream gate. The schedule depends on the
  earlier word, rank and time. Neither operand sets the schedule.
* [Relay.cascade](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayCascade.lean)
  takes a write on ray 118 and uses its new value together with
  the live ray 30. [Relay.covers](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayInputs.lean)
  proves that all four current pairs remain attainable at every
  later tick. [Relay.comparisonChain and Relay.pinsChain](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain.lean)
  combine both properties for each selected first write, across
  the four physical initializations.

This links two successive operations. The proof gives a third
address beyond 118 and establishes joint dependence there. It leaves
open whether repeated promotions can continue without limit. The
two low bits have a short recurring cycle, and the orientation
still prevents higher rays from changing lower ones.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay
```
