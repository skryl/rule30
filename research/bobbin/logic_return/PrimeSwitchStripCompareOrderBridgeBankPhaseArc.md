# A written register supplies later control

Use the same [one-pin pair](PrimeSwitchStripCompareOrderBridgeBankPhase.md)
for all destinations. A physical gate on ray 118 takes a bit from
ray 30 and writes a new value. Within three further ticks this
stored value departs for an arbitrarily distant control. The two
possible inputs give different controls at that same place and time.

## How the transfer works

Suppose the sender has half-period 2p. Compare the state at tick t
and tick t+p. Let D(t) be the XOR of these sender readings. Then
D(t+p) is the complement of D(t). Given any fixed lag d, there
must be a date u when D(u) is one and the two control values at
the later register disagree at u+d.

To see why, suppose there were no such date. Within each block of
2p ticks, pair the ticks that are p apart. For a pair whose first
D is one, the corresponding later controls must coincide. Otherwise
the second control must coincide with the first one of the next
block. Their total XOR therefore telescopes, with the only boundary
terms coming from the first D values that are zero. Over one
half-period of the later register those terms agree at both ends.
That would return the later bit to itself when it must complement.

[Pairing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArc.lean) ·
[Finite window](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcWindow.lean)

For the two concrete inputs, p is four. Find the last preceding
date b with D(b) zero. Then b+1 is the first tick of the current
disagreement, no earlier than u−3. Ray 118 gets a fresh input
after a 43-tick flight from 30. Its old value agrees on the two
rows. While waiting to leave, its updates have identical controls.
The stored distinction survives until the second departure.

[Last write and storage](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcStore.lean) ·
[Selecting the departure](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcPick.lean) ·
[First transfer](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcFirst.lean)

## Where the second flight lands

At a protected target j the guard j−1 stays zero. The equation
for that guard forces j−3 and j−2 to agree. One of this equal
pair has even address and receives a maximum-speed flight from 118.
Both initial rows have the same path mask.

* For even j the flight reaches j−2, the direct target input.
  A separate sensitivity proof holds the old target and guard
  fixed while changing only the launching bit.
* For odd j the flight reaches j−3. Its companion j−2 performs
  the actual target update. Changing just the launching bit in
  a diagnostic run breaks the guard at the next tick and leaves
  that next target bit unchanged.

The selected operation recurs every target half-period with the
opposite old target on each orbit. The two old targets may differ
between inputs. In that case the opposite actions write equal
values. This theorem guarantees different actions and the first
stored distinction. The [one-pin copy theorem](PrimeSwitchStripCompareOrderBridgeBankPhase.md)
guarantees equal old targets on its own schedule.

[Two control copies](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcControl.lean) ·
[Both geometries](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcFlight.lean) ·
[Recurring transfers](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcSeries.lean)

## A two-flight replay

The [native experiment](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase_arc.py)
uses a known prefix return to replay the scheduled contact at
3533038 at the earlier congruent date 542030. Ray 30 departs at
434984. Ray 118 receives the pin Q at 435027 with old value one.
The new bit NOT Q departs immediately at 435028 and arrives on
ray 214122 after 107002 more ticks. Ray 214124 writes Q. The next scheduled contact is sixteen
ticks later. Its earlier replay at 542014 has the opposite old
target and gives NOT Q. Both masks are
zero for both launches. These dates and the third numerical
address are finite checks.

The routes start again at 30 each time. Neither the scheduling
calculation nor any diagnostic perturbation participates in the
ordinary evolution. Carrying a sequence of independently computed
decisions through an unbounded number of successive registers
remains open.

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcSeries
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase_arc
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase_arc
```
