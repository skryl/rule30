# When can an input cause a long read?

Take the [controller with arbitrary western data](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.md).
Count its launches from zero, at ticks 8192 × n. A wait through T
means that the two monitored cells remain high through relative
tick T, including both endpoints.

For **every** western input, and any fixed T, there are just two
possibilities.

- No launch waits through T.
- Exactly one residue class of launches waits through T. Its
  modulus is 2 raised to the number of ranks whose generated
  depth is at most 2T on the blank input.

Thus a western input can change the phase or suppress every long
wait at that threshold. When a long wait occurs, all subsequent
launch traces through T agree with the corresponding traces from
the blank input, starting there at launch zero.

For example, the first four generated depths are 7, 8, 10 and 12.
At T = 5 the modulus is 8. Copying the first ten western cells
from each of eight consecutive launch rows onto blank memory gives
all eight phases. Setting depth 1 alone blocks every long wait.

## Why the address chosen by the comparison is first

Suppose launch s reads the generated depth of rank k, with any
payload. The [comparison](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInput.md) selects a strictly deeper
address at s + 2^k on finite inputs. Every launch strictly in
between reads a **shallower** address. In fact an offset of
2^i times an odd number, for any i below k, always selects the
generated depth of rank i. The data west of the current marker
cannot affect that result.

## Proof and replay

- [Wait](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWait.lean) shows that waiting through T is exactly
  the absence of ones at depths 1 through 2T.
- [Shift](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitShift.lean) and
  [Period](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitPeriod.lean) give the exact phase and
  modulus. They use agreement on the eastern half-row and the
  return of any finite memory prefix.
- [First](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitFirst.lean) proves the intervening
  addresses for all ranks and arbitrary western extensions.
- [Replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait.py) checks the eight phases in the example,
  the blocked input and both payloads at each of the first
  five generated depths. Run
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait`.

The launch clock remains fixed. The statements constrain read
locations and timing within this controller. They do not identify
a general instruction set or classify arbitrary Rule 30 orbits.
