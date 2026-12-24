# Independent register values and a one-tick choice at unbounded ranks

On the [switching orbit](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTower.md),
every finite word of active register values occurs. Over one complete
sweep each word occurs exactly once. The gate at 58287 can distinguish
a hold from an invert at arbitrarily high registers, with **all other
sampled register values fixed** through any chosen finite width.

The result compares phases. Cells between the sampled registers
can differ, including the incoming physical control at the receiver.
The comparison by itself does not show that an isolated change at
58287 would reach the distant site in one tick.

## A sweep

Measure time from the end of the first visit. Let P = 5,473,728.
The gate is rank zero. Rank n complements under a shift by P × 2^n,
and every lower column returns. Work after the relevant ranks have
settled.

At any starting time s observe the first m ranks every P ticks, for
2^m samples. To prepare a desired word, begin at s. Check the lowest
rank. If needed advance by P to reverse it. For each further rank i,
advance by P × 2^i if its current bit is wrong. This leaves the lower
bits unchanged. The total advance is less than P × 2^m. If two samples
match on the first m bits, their separation is a multiple of P × 2^m.
This proves uniqueness.

## The actual updates

At rank n the XOR of the old and new bit over a block of P ticks
is a function of the n lower register values alone. XOR the table
over all 2^n inputs. Successive old and new values cancel except
for the first and last, which are opposite. The parity is one.
In particular every lower input is essential. For any chosen
lower bit, some two settings that differ only there yield opposite
commands.

The same argument shows that at **some ordinary tick** inside the
P-tick block the one-tick transition has odd parity. A single phase
u less than P works at unboundedly many ranks. This last existence
proof does not specify the numerical value of that phase.

Take any such target n. Choose a finite observation width m greater
than n, and freely fix all values from rank n through m − 1. Two
samples exist with these properties.

* The gate at rank zero is opposite. All other observed ranks agree.
* Both target guards are zero. The physical control cells immediately
  before those guards differ. One run holds the target and the other
  inverts it in the next ordinary tick.
* The two corresponding pairs of visits on the original orbit use
  opposite near and far routes. The samples can be taken arbitrarily
  late at the same offset u in their respective two-visit intervals.

An analogous one-tick comparison works for any other selected lower
rank. The rest of the lower context can depend on the target and on
which lower input is being tested.

## Finite initial patches

A selected word can also be installed by taking its computed phase
as the initial row. For a fixed offset, the entire prefix strictly
below rank zero is independent of the data and width. With blank
initial data above the gate, these phases have a common periodic
western exterior and a blank eastern exterior. The address of
**every** permanent rank is preserved. Two such finite preparations
can realize the hold and invert on their very first tick.

The four literal gate inputs are used to generate the original
orbit. A phase loading starts later on that orbit. It does not
repeat the input computation. This is programmable initialization
of the represented word. The construction leaves open how to
perform arbitrary independent changes to it during an unbounded
computation.

## Proofs and replay

* [assigned](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords.lean#L58), [count and once](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsCount.lean#L11)
  prove the sweep and uniqueness.
* [odd and step](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsFold.lean#L59) and
  [actual and update](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsUpdate.lean#L28) give the tables
  and their meaning on ordinary Rule 30 trajectories.
* [compare](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsSense.lean#L28), [common and remote](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsSingle.lean#L60)
  and [unbounded](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsRoutes.lean#L53) give the one-bit
  comparisons and their two routes.
* [sameRank](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsLoad.lean#L57), [fixed and loaded](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsBlank.lean#L17)
  and [combined](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsReady.lean#L55) handle the initial patches.

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words.py) uses the small P = 1 example
with ones at rays 0 and 1 and blank exteriors. At tick 200000 it
starts a sweep of five sampled registers. It verifies 52 comparisons
covering each target, each lower input and all assignments from the
target upward. The numerical sites belong to this small example.

| Ray | Control table in increasing lower-word order |
| ---: | --- |
| 3 | 1 |
| 8 | 01 |
| 29 | 1101 |
| 400 | 01101000 |
| 87867 | 0101010000010100 |

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words
```
