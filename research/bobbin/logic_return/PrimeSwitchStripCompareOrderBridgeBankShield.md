# A computed bit controls a second register on a fixed schedule

An autonomous comparison of positive counts can repeatedly change
a second register. Both outcomes use exactly the same address and
clock. For a lower register on ray 30, the second register is on
ray 118 and the selected operation repeats every eight ticks.
Ray j at time u means the physical cell j−u.

In this replay Q is the computed comparison or a single deep bit.
Each pair records the old and new contents of ray 118. Intervening
Rule 30 steps also update that register.

| Source | Q loaded on ray 30 | First contact | Next contact |
|---|---|---|---|
| 2 ≤ 1 | 0 at 2331 | 1 → 1 at 3969 | 0 → 0 at 3977 |
| 1 ≤ 2 | 1 at 2331 | 1 → 0 at 3969 | 0 → 1 at 3977 |
| Pin 0 | 0 at 105 | 0 → 1 at 1744 | 1 → 0 at 1752 |
| Pin 1 | 1 at 105 | 0 → 0 at 1744 | 1 → 1 at 1752 |

The dates and starting values in the table come from finite replay.
The repeated operation and alternation of old target values hold
indefinitely by the following Lean results.

## How the common address is found

The [bank](PrimeSwitchStripCompareOrderBridgeBank.md) loads Q at rank
n alongside any independent assignment W to the n lower taps.
The west background has period 28 and the east is blank. The
previous higher-rank test could use different dates on each run.

1. [Shield.found](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShield.lean)
   searches one reference cycle for the first permanently zero ray
   beyond the loaded tap. It exists before the next reference tap.
   Call its eastern neighbour J and the cycle length P = 8·2^n.
2. [Shield.reached](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldSync.lean)
   proves convergence through the zero ray. Whenever a cell goes
   high, its eastern neighbour forgets its old value one tick later.
   At most P ticks per ray therefore suffice to erase arbitrary
   eastern discrepancies up to and including the zero. The value
   at J may still differ.
3. [Shield.distinguish](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRead.lean)
   shows that any P consecutive write decisions at J, once settled,
   uniquely identify all of W and Q. The control at J−2 and the
   adjacent zero at J−1 determine the earlier rays by reversing
   the local rule. The period extends a matching window as far as
   this argument needs.
4. [Shield.choose and Shield.write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldSchedule.lean)
   choose a phase where the two possible Q values give different
   controls. At every such phase the physical update is
   R ← R XOR Q XOR sign. The time, address and sign use only n, W
   and the load time. [Shield.uniform, Shield.swapped and Shield.single](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldUniform.lean)
   apply this schedule to arbitrary installations, opposite
   comparisons and two rows differing at one deep pin.
5. [Shield.packed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldPacked.lean)
   and [Shield.firstGate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldLiterals.lean)
   certify ranks zero and one at rays 30 and 118. Kernel-checked
   masks through tick 168 also show that rays 30 through 116 all
   go high in a cycle. Thus the first guard is exactly 117.
6. [Shield.firstPair](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRepeat.lean)
   places the first visit 1632 to 1639 ticks after loading. The old
   target complements every eight ticks, so the chosen operation
   encounters both target values every sixteen ticks. The proof
   works with arbitrary data beyond the installed prefix.

The common operation reuses one computed decision. It does not
supply fresh independent choices on successive contacts. For larger
n the first guard may be earlier than the next reference tap.
Alternation there requires the additional equality in
`Shield.everyVisit`. Higher rays still cannot write back to lower
rays in this orientation.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRepeat
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_shield
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_shield
```

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_shield.py)
builds the schedule from the reference clock, then checks every
intervening update on the actual light cone. It never modifies
the row during evolution.
