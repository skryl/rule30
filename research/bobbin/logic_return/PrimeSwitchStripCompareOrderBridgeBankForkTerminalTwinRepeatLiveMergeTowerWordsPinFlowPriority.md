# Read the first occupied slot and compare it with a register

A fixed Rule 30 receiver accepts an arbitrarily long line of
records. It skips empty slots, reads the first occupied one,
overwrites a separate old bit V with the data B, and compares
the two bits. The first low on ray 9 announces the write.
If every slot is empty, that ray stays high forever.

## Literal input

The receiver at sites 0 through 9 is 11001000V1. Put slot 0
immediately to its left, slot 1 immediately left of that and
so on. Write each slot in increasing physical site order.

| Record | Eight cells |
|---|---|
| Empty | 00000000 |
| Occupied, B = 0 | 00000001 |
| Occupied, B = 1 | 00000011 |

Use blank exteriors. The first-read and logic results also hold
for any suffix east of site 9. No other input, controller
schedule or modification during the run is needed.

## First write and downstream gates

Suppose k is the least occupied index. Set T = 4k + 5. Read ray
j at physical site j−t at tick t. This is a fixed moving readout
independent of the input length.

| Tick | Physical readings |
|---|---|
| Every t below T | Ray 9 stays high |
| T−1 | Rays 6, 7, 8, 9 hold NOT B, 1, V, 1 |
| T | Rays 8, 9, 10 hold B, 0, NOT V |
| T+1 | Ray 10 holds the equality test V = B, ray 12 holds V |
| T+2 | Rays 11, 12, 13 hold NOR(V,B), V XOR B, V |

At T+1, the equality test is the actual left input of the
second write to ray 12. The other inputs include V and its
complement, so the new value is the negated equality test.
The selected B has toggled the second receiver exactly when high.

The leading marker moves two rays per tick across the blank gap.
Its trailing data bit complements each tick. Every empty slot
takes four ticks, restoring both the incoming pair and the
[receiver clock](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanout.md).
This reduces an unbounded delay to one bounded calculation.

## A lasting effect on the register

Compare two runs differing only in V. Until the write they have
opposite bits on ray 8. From T onward the entire prefix through
ray 8 agrees. On empty input the difference at 8 survives forever.
This gives another consequence of the same physical read.

Use n independent occupancy flags with all payloads zero. The
truth table of **ray 8 at every tick t ≥ 4n+1** has odd parity
on the n flags and V. Only the all-empty flags give unequal
outputs when V changes. The Boolean function therefore has
algebraic degree n+1. All n+1 inputs are separate literal cells.

The low event detects a nonempty input with no false positives
on an empty one. Silence has no finite acceptance time by itself.
The event criterion uses the first low only. This is a first
read of prepared storage, with no general return to the next
logical record and no universal computation or halt detector.

## Verification

* [raw](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityTape.lean#L24),
  [arrived](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityFlight.lean#L36) and
  [read and write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityRead.lean#L39) give the placement
  and the exact arrival state.
* [any and exactTime](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityAlarm.lean#L47) characterize
  the local event on arbitrary record streams.
* [toggle](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityReceiver.lean#L67) and
  [result](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLogic.lean#L73) prove the second write
  and all three outputs.
* [erased](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityMemory.lean#L24),
  [different](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityDegree.lean#L51) and
  [degree](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityDegree.lean#L110) prove the lasting
  dependence on the whole word.

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority.py) tests all 162 four-slot
assignments, an empty finite sample and all four combinations
of B and V after 8192 empty slots. The four long reads first
fire at tick 32773. It also checks the seven-flag parity on
nine successive ticks. The infinite statements use the proofs.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority
~~~
