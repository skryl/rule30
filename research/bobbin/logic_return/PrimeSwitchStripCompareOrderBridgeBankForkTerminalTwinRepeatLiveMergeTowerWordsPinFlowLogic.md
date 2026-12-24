# A two-input gate with unbounded recurring fanout

Start with seven cells on a blank line. A and B are independent
literal input bits at sites 5 and 6.

~~~
…000 11010AB 000…
     0     6
~~~

The result is **Q = (NOT A) AND B**. With a complemented second
input this is NOR. Rule 30 computes its complement at ray 7 on
tick 2 and Q at ray 29 on tick 33. Ray 29 then complements every
four ticks. As usual ray j is the physical site j−t at tick t.

| A | B | Ray 7 at 2 | Ray 29 at 33 | Ray 29 at 37 |
|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 1 |
| 0 | 1 | 0 | 1 | 0 |
| 1 | 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | 0 | 1 |

## Unbounded simultaneous copies

For any N and any minimum distance, N disjoint receivers start
with the same old bit across **all four runs** and write Q on
the same tick, up to a common polarity. This repeats periodically
forever at those receivers. Only their addresses, first visit and
period depend on the requested width and distance.

The key is to keep three of the four inputs indistinguishable in
the interior. At every tick t, the runs with Q = 0 agree on all
rays through 2 + 2t. The remaining distinctions fit within four
cells next to the right light front. Two local OR terms at the
edge of this common region are always high. The next tick extends
the common region by two rays. The active case Q = 1 carries a
persistent phase difference at ray 29. Apply the
[one-pin fanout theorem](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout.md)
to the two runs with A low, then wait until all selected receivers
are inside the common region. Both literal inputs have sensitive
paths to the writes when the other input enables them.

## A bank of thirteen with a bounded settling time

These receivers use the current value of ray 29 at every
tick t = 3384 + 4n, for n ≥ 0.

~~~
93  105  130  134  150  162  177  188  226  294  303  335  370
~~~

Each receiver j sees the triple (ray 29, 0, 1) on j−2, j−1, j.
One tick later it holds the negated control. It returns high by
the next visit. The outputs are Q on even visits and NOT Q on
odd visits, numbering from zero.

For these thirteen the signal at tick 33 suffices. Keep only the
common lower prefix through ray 28 and the bit on ray 29 then.
The entire higher suffix may be arbitrary. Each of rays 29
through 369 goes high at least once in eight ticks on the settled
reference. A high overwrites the next ray, advancing agreement by
at least one position every eight ticks. Starting at 656 this
takes at most 341 × 8 ticks. In particular the result holds with
any initial suffix beyond ray 29. No cells are changed during a run.

The theorem for unbounded N uses the seven-site seeds with blank
exteriors. It has no comparable arbitrary-suffix guarantee for
all distances. The copied value is one Boolean result. The
construction leaves open how to feed many independent results
into a continuing program.

## Proofs and replay

* [sealed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogic.lean#L52) and
  [interior](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicSeed.lean#L73) prove agreement behind
  the advancing front.
* [first](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicRead.lean#L9),
  [coupled and output](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicOutput.lean#L33) and
  [broadcast and inputs](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicGate.lean#L18) prove the
  gate and its arbitrarily many receivers.
* [covered](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicThirteen.lean#L49),
  [propagate and distributed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicDrive.lean#L18) and
  [enough and unrestricted](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicRead.lean#L26)
  give the bounded thirteen-receiver guarantee.

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_logic.py) compares all four seeds,
checks thirteen receivers on three initial suffixes and looks
for larger families. In the 2048-cell sample it finds 44 outputs
of Q and 47 of NOT Q at different phases of the same joint cycle.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_logic
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_logic
~~~
