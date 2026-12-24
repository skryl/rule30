# Repeated decisions from one changed input

Keep the [controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPin.md)
and the entire initial word fixed except for one literal pin.
Compare the two ordinary Rule 30 runs, with no edits along the way.
In **every five consecutive rays** above the source, arbitrarily
late, a receiver has the same old bit in both runs and different
new bits one tick later. One run holds the bit. The other inverts it.

There is a quantitative guarantee. Suppose a source at ray H
differs on every tick after time S, and its value on the first
run complements after P ticks, with P positive and even. Take
any distance d ≥ 0 and any start time t ≥ S. In the band
H+d through H+d+4, one such update starts in the next

    6 × (d + P + 6) ticks.

At least one fixed receiver per band does this infinitely often.
The bound is for the band as a whole. A ray j means physical
position j−t at tick t.

## Two physical sources

* At H = 58287 set command A high and vary only the B pin.
  The AND gate computes the complementary choices at tick three.
  They continue to select both addressed operations in opposite
  phases. Here S = 2736864 and P = 5473728. The claim holds for
  any common higher suffix.
* At any rank n of the higher [loaded word](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords.md),
  vary only its literal bit. Here S = 0 and
  P = 5473728 × 2^(n+1), indexing the higher registers from zero.
  All lower cells agree throughout.

In either comparison, exactly one effective incoming control
differs at each witnessed update. The left input always matters.
The middle input matters when the old bit is zero. A path of
actual differences connects the initial pin to the updated bit,
with sensitivity on at least one of the two local configurations
at each step.

## Why five cells suffice

Compare each pair of rows by XOR. Assume this disagreement mask
stays fixed in a width-five window. If the first two mask bits
are zero, the two adjacent traces reconstruct the next lower trace
one tick at a time. Sustained equality would reach back to the
source and contradict its permanent disagreement.

Otherwise, a finite Rule 30 identity forces the last two cells
to take the other run's previous values. Repeating the identity
forces period two. Reconstruction would give period two at the
source as well, impossible since the source complements after
an even number of ticks.

Thus every d + P + 6 ticks the mask must change. Until a common
old bit splits, every change decreases the number of different
bits in the window. Five decreases exhaust it. A sixth interval
forces a split.

## Scope and verification

The same two initial patches suffice for all distances and all
times. The witnesses can occur well inside the light cone.
This result supplies recurring input-sensitive operations. It
does not identify independent instructions at each band, give
random access to chosen data, or return the new values to H.

* [rigid](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow.lean#L13), [lower](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowWindow.lean#L18)
  and [noisy](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowOscillator.lean#L17) prove the local
  identity and the bound on fixed masks.
* [fall](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowWeight.lean#L60) and
  [frequent and fixedSite](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFrequent.lean#L24)
  prove the interval and recurrence statements.
* [source](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowControl.lean#L62),
  [direct](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLoaded.lean#L33) and
  [controller and register](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowRoute.lean#L59)
  give the two single-pin realizations.

The [replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow.py) independently checks all 1024 inputs to
the five-cell identity. It uses short-period sources at 8, 29,
400 and 87867 taken from the seed with ones at sites 0 and 1.
Only the initial source bit changes. For each pair the native
runner checks all complete sliding intervals in 256 overlapping
bands over 2048 ticks. These numerical sources test the general
lemma at smaller periods.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow
```
