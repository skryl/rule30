# A computed record returns as the next input

One 42-cell Rule 30 patch repeatedly reads a register C, compares it
with B, updates C, and uses the result to control a separate write to F.
The cycle runs forever. A and B choose the operation. All six bits
A through F can be varied independently on the initial row.

## Initial row

Write this word from site −29 through 12, left to right. The spaces
are for readability. Everything farther east is zero. Everything
farther west is arbitrary, so a zero background works on both sides.

~~~text
FED C1 000000 B1 000000 A1 000000 11 0010110011111
~~~

The four marked bits appear in reverse order from the receiver.
They use the same record layout as [the four-write circuit](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLink.md).
The new thirteen-cell program on the right returns the circuit to its
entry configuration with an updated register.

## One cycle

At the start tick S = 4096n, all the fixed cells and A and B are
back at their original offsets relative to site S. The current register
values C, D, E and F occupy offsets −26, −27, −28 and −29. The receiver
moves west from S. Sample physical site S − t at tick S + t.

| t | Value |
| --- | --- |
| 1 | 0 |
| 5 | A |
| 9 | A equals B |
| 13 | C XOR NOR(A,B) |

The last write comes from the following sequence. Each row advances
four ticks and four sites east.

| t | Physical site | Value |
| --- | --- | --- |
| 5 | S − 21 | B equals C |
| 9 | S − 17 | B equals C |
| 13 | S − 13 | C XOR NOR(A,B) |

All three sites lie on the target's right-going path, physical position
tick − 26. Changing only the starting C changes every bit along this
path. At the next entry the target stores exactly the answer from t = 13.
The following cycle uses that value in its comparison with B.

## What the update controls

The register equations hold at every cycle boundary.

~~~text
C' = C XOR NOR(A,B)
D' = D XOR [A = B]
E' = E XOR NOR(A,B)
F' = F XOR H(A,B,C,D,E)
~~~

| A | B | H |
| --- | --- | --- |
| 0 | 0 | C AND D |
| 0 | 1 | 0 |
| 1 | 0 | NOT C |
| 1 | 1 | E |

For A = B = 0 the following cycle toggles F exactly when the computed
C' and the updated D' are both one. For example start C = D = F = 0.
The first cycle sets C and D to one and leaves F at zero. The next
cycle writes one to F and restores C and D to zero. F now changes on
every other cycle. The evolving target values are used directly.

## Checks and limits

- [Frame and flow](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturn.lean) prove that the moving right
  boundary evolves by the packed update on arbitrarily large western
  extensions. [Gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnGate.lean) proves controller return.
- [Read](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnRead.lean) installs the earlier physical receiver
  and [Reuse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnReuse.lean) connects its result to every
  following comparison. The theorem `transport` covers all ticks.
- [Spread](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnSpread.lean) interleaves all 64 inputs bit by
  bit. Lean verifies each lane evolves independently and checks 4096
  packed steps in the kernel. [Load](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnLoad.lean) verifies
  the input and output encodings. [Drive](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDrive.lean)
  proves the four-register equations and the cross-cycle dependencies.
- Run [the independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return.py) with
  `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return`. It follows physical
  sites on each uninterrupted orbit. It checks all 64 inputs for three
  cycles and four examples for eight cycles.

The register equations describe a finite reversible machine. At this
speed the four right-going registers can drive activity farther west,
but later activity farther west cannot affect the control cells. A
mechanism to read unbounded working data into a continuing computation
is still needed.
