# A remote rewrite chooses the next permanent register

A computed memory bit is read and overwritten on one ray.
Once the lower region recovers, the new bit selects the first
ray that permanently flips after a shift of 16 ticks. The two
possibilities are **87867 and 229338**.

Only four literal cells vary in the initial interval 0 through
58287. The rest is identical, with both exteriors blank. The
proof of the address and the later commands even permits an
arbitrary initial suffix beyond 58287.

## From the two local NOR gates to the selected address

At tick 1 ray 53204 stores U = NOR(A,B), from pins 53204 and
53203. At tick 3 ray 58287 stores S = NOR(C,D), from pins
58285 and 58284. Here ray j is physical position j − t at
tick t. The distant memory remains readable up to a fixed phase
on every tick from 3 through 2541.

At tick 2541 three consecutive rays 58285 through 58287 literally
hold B, A and S. Their ordinary Rule 30 update gives
B XOR (A OR S). Both old target values occur independently of
the operation.

| A | B | Update at tick 2542 | Memory at tick 2544 |
| ---: | ---: | --- | --- |
| 0 | 0 | Hold S | S |
| 0 | 1 | Invert S | 0 |
| 1 | 0 | Set one | 0 |
| 1 | 1 | Clear | 0 |

The memory at tick 2544 therefore equals U AND S. If A is high,
the high middle input at tick 2541 erases the prior distinction.
With A low and B high, that erasure happens at tick 2543.
With both low the original distinction persists indefinitely.

The memory can change again during the transient. At tick 7056
the entire prefix through 58286 has returned to one common
reference state, and the memory bit again equals U AND S.
This is a recovered control region with one surviving answer.

| Recovered bit | First active ray | Action at ray 87867 |
| ---: | ---: | --- |
| 0 | 87867 | Hold, then invert |
| 1 | 229338 | Clear, then clear |

The two consecutive actions recur every 16 ticks from
7056 + 16 × 171051 onward. Their middle control cell is the
literal recovered bit. The far address also inverts on the
one branch six ticks after the first action.

The [earlier single-pin observation](PrimeSwitchStripCompareOrderBridgeBankForkTerminal.md)
at 58287 now has an exact counterpart. Once the lower prefix
is installed, either outlet bit selects its corresponding address.
The different 53208 experiment with terminal 183184 remains a
numerical result.

## Scope and verification

The permanent address proof needs no externally imposed clock
or runtime edit. It gives two branches on four input bits. A
general mechanism for accessing and preserving an unbounded
sequence of independent data records remains open.

* [Initial pins and gate preparation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinPins.lean#L33)
* [Readability before contact](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinKeep.lean#L39)
* [Actual write, erasure dates and restored prefix](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinTransfer.lean#L35)
* [Address from the physical result](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinSelection.lean#L36)
* [Finite phase windows](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinWindow.lean) and [first flip](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinActive.lean#L54)
* [Later physical writes](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinWrites.lean)

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin.py) obtains the reference
preparation independently by running 0x2473 for 176768 ticks,
then cutting off the suffix beyond 58287. It checks all 16
inputs, including the full recovered prefix, the first flip
and the controls at earlier equivalent phases. The unit tests
verify the small initial cones and all four update modes.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin
```
