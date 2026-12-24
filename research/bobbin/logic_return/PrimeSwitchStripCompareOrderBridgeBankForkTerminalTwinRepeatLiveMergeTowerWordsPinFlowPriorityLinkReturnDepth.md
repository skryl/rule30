# Repeated reads of arbitrarily deep generated records

A fixed 39-cell Rule 30 seed generates new record markers at unbounded
depths in the memory behind the [returning controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturn.md).
Each marker and its data reach a two-cell receiver on infinitely many
occasions. The marker opens a gate that compares the incoming bit
with the old bit. The controller keeps running throughout.

Start with C high and all memory to its west blank. For any fixed
A and B write this row from site −26 through 12. Both backgrounds
are zero.

~~~text
11 000000 B1 000000 A1 000000 11 0010110011111
~~~

## Finding a record

In the frame moving one cell east per tick, measure depths west from
C. Depth d at tick S means physical site S − 26 − d.

Choose any nonnegative rank k and let P = 8192 × 2^k. At tick P
let d be the smallest positive depth holding one. Then

- k < d ≤ 2P. The first such depth exists at every rank.
- Doubling P strictly increases d.
- At every odd multiple of P the same depth d again holds one,
  all the cells between it and C are blank, and the next bit to
  the west supplies a payload. At even multiples of P the cell
  at d is blank.

These are simultaneous facts about one fixed orbit. The initial
patch does not depend on the rank or on any later data.

## The read

For each epoch S = nP, follow the two cells at physical sites
S − t − 26 and S − t − 25 at tick S + t. Let T = ⌈d/2⌉.
Both sites remain high for 0 ≤ t < T. At t = T,

- if n is a multiple of four both are still high,
- if n is odd at least one falls. The first cell falls when d
  is even and the second when d is odd.

Write J for the indicated cell's physical position at this event.
Its western neighbour at J − 1 now holds the generated payload XOR
the parity of T. The old bit at the receiving slot was the parity
of d. At the next tick, site J contains the equality test of those
two bits. If the next doubled epoch has depth d + 1, both the
payload and the comparison alternate at successive odd epochs.
If the next depth is larger, they repeat unchanged.

For A = B = 0 the independent replay gives the following first examples.

| P | d | T | Payloads at P and 3P |
| --- | --- | --- | --- |
| 8192 | 7 | 4 | 1, 0 |
| 16384 | 8 | 4 | 1, 1 |
| 32768 | 10 | 5 | 0, 0 |
| 65536 | 12 | 6 | 1, 1 |

## Why it works

A right-moving bit updates by XOR with a function of the next two
bits to its east. When the whole eastern region returns after P
ticks, the next bit either stays or flips. It therefore returns
after 2P ticks. The controller returns through C after 8192 ticks.
This proves the depth bound from below even for arbitrary initial
western data. The initial one at C also travels west at unit speed
on the blank background, so the bit at depth 2P is high at tick P.

In the opposite frame the first differing bit travels at speed two.
While it crosses the blank gap it stays high and its neighbour
inverts once per tick. On arrival it flips the first marker in
the controller that it reaches. This produces the comparison
without an intervention.

## Scope and checks

- [Depth](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.lean) proves the general return bound.
  [Record](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRecord.lean) proves existence and strict growth.
- [Epoch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthEpoch.lean), [Signal](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthSignal.lean)
  and [Read](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRead.lean) prove marker, transport and comparison.
  [Repeat](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRepeat.lean) relates payload changes to the next depth.
- [Orbit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthOrbit.lean) states the physical measurement.
  Theorem `unbounded` gives unbounded first-event delays for this family
  of observation windows on one seed.
- Run the [physical replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth`. It checks all four
  controllers at ranks zero through three.

The epoch and moving observation window are chosen by the observer.
The comparisons occur in ordinary Rule 30. The result does not give
the controller an instruction for choosing an arbitrary stored address.
It does not turn these recurring events into a halting signal.
