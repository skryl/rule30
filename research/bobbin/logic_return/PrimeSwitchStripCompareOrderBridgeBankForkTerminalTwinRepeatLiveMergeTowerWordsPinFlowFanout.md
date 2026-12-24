# Unbounded simultaneous copying from one fixed pin

Set sites 0, 1 and 4 to one. Put input B at site 8. Leave the
rest of the line blank.

~~~
…000 11001000B 000…
     0       8
~~~

For every positive N and every minimum distance, there are
**N disjoint receivers that copy B on the same tick and do so
periodically forever**, up to a common polarity. The two initial
rows above work for every N. Increasing N changes which cells
and times witness the result. No further inputs or interventions
are used.

Each receiver has the same old bit in both runs, so it holds
in one and inverts in the other. In each run its entire local
triple matches that of every other selected receiver. The
receivers are separated by at least four sites. At tick t
ray j means physical site j−t.

## A concrete family of 44

At ticks 2706 + 16n for every n ≥ 0, the following 44 rays
all read the triple B, B, 1 at j−2, j−1, j. One tick later
the receiver j holds NOT B.

~~~
82    177   231   237   245   277   282   290   297   308   419
476   506   562   570   610   876   977   1103  1132  1161  1179
1200  1216  1273  1309  1314  1329  1350  1389  1407  1459  1470
1485  1491  1513  1561  1589  1640  1647  1686  1749  1860  1954
~~~

[witness](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutWires.lean#L44) proves the initial
traces, positions and a complete prefix return through 1954
in Lean, then propagates the equality for every n.
All sites are reached by ordinary Rule 30 evolution.

## Why the number is unbounded

The source at 8 complements after P = 2 ticks. Its two
versions always disagree. A [five-cell bound](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow.md)
then guarantees at least one common-old, opposite-new operation
in every 6(d+P+6) ticks in the band starting d rays above the source.

Begin a band every eight rays beyond distance r. Group the
bands by indices 2^n through 2^(n+1)−1. Set C = 6(r+P+22).
In C × 2^m ticks each band in group n < m contributes at
least 2^(m−n) operations on distinct ticks. Each group contains
2^n bands, giving 2^m operations per group. Averaging over time
gives at least m/C disjoint operations at some common tick.
Take m large enough for 64N. Six Boolean tests then select N
receivers with identical three-cell inputs in each run.

The calculation works in every sufficiently long interval.
Start it after the finite region through the last band has
entered a common period. All the selected triples then recur.
The bounds are large, but effective.

## Other sources and limits

The same result holds for the changed command pin in the
[recurring controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive.md)
and for a literal change to any one register of the loaded word.
The copied information is a single bit. There is no independent
choice of each receiver's value. This does not supply an
addressed return path or an unbounded program.

* [sum](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutScale.lean#L47), [peak](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSelect.lean#L20)
  and [simultaneous](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutBatch.lean#L42) prove the count.
* [shifted](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutClock.lean#L38) and
  [repeatable](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutRepeat.lean#L34) prove the returns.
* [combineTests](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutChoose.lean#L31),
  [copies](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutUniform.lean#L44) and
  [transmit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSignal.lean#L41) give the common
  orientation and old bit.
* [unlimited](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSmall.lean#L58) specializes the
  construction to the two nine-site inputs.

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_fanout.py) detects joint prefix returns,
groups the gates by their two raw triples and checks the old and
new bits. In widths 128, 512, 1024 and 2048 it finds families of
6, 14, 24 and 44 disjoint receivers respectively. These counts
are lower bounds.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_fanout
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_fanout
~~~
