# Unbounded active registers on the same switching orbit

The [four-input rewrite](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMerge.md)
has more than the two addresses it visits. Its computed bit at ray
58287 is the first of an **infinite sequence of strictly increasing
registers**. Every higher one lies beyond both visited addresses,
87867 and 229338. The result holds for all 16 inputs and for every
choice of the initial suffix above 58287, including a blank suffix.

On this same orbit one can observe arbitrarily long consecutive
chains of register updates. The length can be chosen after preparing
the input. The value held by one receiver at the end of a block is
the sender value at the beginning of the next block.

## Why more registers must exist

Rays are numbered by j, with physical position j − t at tick t.
Take the end of the first visit, tick 2,736,864, as the time origin
and ray 58287 as the spatial origin. Put P = 5,473,728 ticks.
Every column below the origin repeats after a shift by P. The
origin complements after that shift. Its value at time zero in
these coordinates is the answer computed at tick 2544.

Two adjacent column histories uniquely determine the next history
to their west by the Rule 30 identity. If the same pair occurred
twice at or above the origin, moving both pairs backward the same
distance would match the complementing origin to a repeating lower
column. That is impossible at any starting time.

A q-periodic pair has only 2^(2q) possibilities. Thus a prefix
through that many higher positions cannot settle to period q.
Starting with a lower prefix of period q, inspect one further
cell after another. The first to fail after an extra period must
toggle every q ticks, because that one-bit return map has only two
states. This gives an effective finite search for the next register.
The bound is enormous.

The register of rank n complements after P × 2^n ticks once settled.
Every lower column then returns. Its immediate predecessor stays low
and the register updates by XOR with the other incoming control on
every ordinary tick. In particular a permanent register needs an
eventually silent guard. The far visits expose highs on all candidate
guards from 58287 through 229336. A later complement pulse also makes
229337 high. This excludes all new permanent ranks through the far
address.

## What one link does

Write L = P × 2^n. Over one L-tick block the sender at rank n
inverts. The receiver at rank n+1 inverts in two blocks. Call the
XOR of the old and new receiver its command. The command therefore
alternates over successive blocks. For a fixed phase of the earlier
columns it equals the sender up to a fixed XOR offset.

Every sufficiently late block has a companion on the **same orbit**
one or three blocks later.

* All columns below the sender agree throughout the comparison.
  The sender is opposite throughout.
* Both receivers start at the same value and finish at opposite
  values. Either old receiver value is possible with either sender.
* At the first differing write the receiver histories have been
  identical. Both guards are low. The other two control cells differ,
  so ordinary Rule 30 holds one bit and inverts the other.

This compares the represented data on two phases. Intermediate
cells above the sender may already differ. There is no assertion
that changing the isolated sender pin at block start would cause
the observed write within L ticks. No such intervention is made.

## Consecutive updates

For any finite length N wait until those ranks have settled. From a
launch time s, link n starts at s + P × (2^n − 1) and runs for
P × 2^n ticks. Its receiver then starts the next link immediately.
Every link has the comparison just described. The companion phases
can differ between links.

There are arbitrarily late launches with the original computed bit
at the start. The first link and its companion also select opposite
physical addresses and opposite types of outgoing contact on the
recurring switch. Both the finite switch and all the new ranks arise
on the same four-pin preparation.

This demonstrates a repeating switch together with unbounded active
storage. The schedule is periodic at each finite width. A long chain
can require a later launch. It remains open how to execute an
unbounded sequence of programmable reads and writes chosen by
fresh data, with a corresponding universal simulation invariant.

## Lean and independent replay

* [apart and noReturn](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTower.lean#L40),
  [locate and higher](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerSeek.lean#L44) prove growth from a
  complementing origin on an arbitrary periodic lower half-row.
* [doubled and physical](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerRank.lean#L46),
  [base and reads](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerSource.lean#L19) and
  [beyond](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerBeyond.lean#L48) place the registers on the
  original switching orbit.
* [opposite and responds](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerPulse.lean#L31),
  [paired](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerPair.lean#L21),
  [alternate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerAlternate.lean#L14) and
  [firstChange](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWrite.lean#L28) prove the comparison for
  every settled block.
* [arbitrarilyLate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerChain.lean#L63) gives the consecutive
  updates. [startsTogether](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerBranch.lean#L41) joins them
  to the original gate and the two physical address choices.

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower.py) exercises the general argument on a
short-period example. Two ones at sites 0 and 1 with blank exteriors
give a complementing ray at 3 with P = 1. The numerical check samples
rays 3, 8, 29, 400 and 87867 from tick 200000, checks all 32 register
words and tests the first differing write on 128 links. The numerical
rays in this example are separate from the new, much larger ranks of
the four-input switch. No numerical locations for those new ranks
are claimed.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower
```
