# A local launch and a variable-depth read

The [returning controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturn.md) now has a fixed launch pattern.
Every positive launch reads a generated record and performs two
consecutive writes at one site. Each read ends on a local change.
No observation rank or predicted delay is needed to recognize it.

## The two tests

Start the 39-cell seed below at sites −26 through 12. Use zeros elsewhere.

~~~text
11 000000 01 000000 01 000000 11 0010110011111
~~~

At tick S the rightmost one is at S + 12. Look at the 13 cells from
S − 26 through S − 14, a fixed offset from this edge.

1. A positive launch is a match of `1100000001000` there with S > 0.
   The same word at initialization is excluded. These matches occur
   exactly every 8192 ticks.
2. Starting at this match, the two cells at S − 26 and S − 25 are
   high. At relative tick t their west-moving positions are S − t − 26
   and S − t − 25. Use the first t when either is low. If both are low
   the eastern one is the marker.

At **every** positive launch this first change exists and is unique.
The tests do not update the automaton. The exact-match theorem concerns
the indicated edge position. It does not rule out the same short word
elsewhere.

## Which record is read

Depth d at launch means physical site S − 26 − d. The read picks the
nearest positive depth holding one. If the eastern cell is low at
the first change then d = 2t − 1. Otherwise d = 2t. The marker and
its following data are generated inside the orbit. Let U and X be
the bits at depths d + 1 and d + 2 at launch.

At the first change let J be the position of the selected low cell.

- At S + t + 1, site J − 1 holds X XOR U. Site J contains the
  comparison C of U XOR (t mod 2) with d mod 2.
- At S + t + 2, site J − 1 holds Y XOR ((X XOR U) OR C). Here Y is
  the actual bit one cell farther west on the preceding tick.

The [general two-write result](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRange.md) supplies the local gates.
Both depth and delay are unbounded along this one orbit. The sequence
is structured. For the launch numbered 2^k × (2n + 1), the read visits
the first generated depth at tick 8192 × 2^k. Finding k describes the
motion mathematically. It is unnecessary for either local test.

## Overlapping reads

Launches are never suspended while a previous read is active. The
selected pairs of sites are separated by at least 16,384 cells at any
shared tick. There are times when arbitrarily many reads are pending
at once. One can select arbitrarily long nested chains in which a later
read finishes both writes before its predecessor reaches its marker.
This is a scheduling result, without a programmable stack operation.

## Verification

- [Launch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunch.lean) proves the edge position and exact
  header period. [Clock](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchClock.lean) checks the 13-cell
  test on the first period in the kernel. [Detector](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchDetector.lean)
  extends the criterion to all ticks and proves the read guarantee.
- [Event](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchEvent.lean), [Select](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchSelect.lean)
  and [Write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchWrite.lean) prove the first change, nearest
  record and physical writes.
- [Nest](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchNest.lean) and [Concurrent](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchConcurrent.lean)
  prove arbitrary nesting and simultaneous activity.
- Run [the replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch`. It scans the edge
  word every tick through sixteen launches and samples both writes.

The edge clock repeats independently of the read results. The proof
does not make the receiver choose a new program instruction or address
in response to its output. It supplies a read event, not a general
halting criterion.
