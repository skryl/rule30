# A generated NOR controls every visit

One Rule 30 orbit computes a bit from two literal inputs, repeatedly
complements it and uses the result to select a physical address. Two
inputs with opposite NOR outputs choose opposite addresses on **every
visit**, however late. The clock is fixed and identical on all runs.

This improves the [hold and set program](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeat.md).
Here the clock never supplies the next stored value. Both possible
old values survive as distinct states, even during the complement
pulses. The sequence is still periodic and contains only one bit of
branch information.

## What runs

A ray j denotes physical site j − t at tick t. Put the two literal
inputs C and D on rays 58285 and 58284. All cells above 58287 are
free and may be blank. All four runs share a periodic western
background and differ only at the two input pins.

At tick 3 the memory at ray 58287 contains Q = NOR(C,D). The same
ray continues to encode Q on **every tick from 3 onward**, up to
a phase independent of the inputs. This includes the ticks during
which the memory bit is changing.

One visit takes 2,736,864 ticks. The clock alternates a hold and a
complement. After the first 32 ticks of a visit, the bit on 58287
selects the first disagreement in a comparison of the last two
16-tick phases, scanning from ray 58287. The selected bit appears
again on 58287 at the end of the visit.

| Visit number | Stored bit | Address for Q = 0 | Address for Q = 1 |
| ---: | --- | ---: | ---: |
| 0 | Q | 87867 | 229338 |
| 1 | ¬Q | 229338 | 87867 |
| 2 | ¬Q | 229338 | 87867 |
| 3 | Q | 87867 | 229338 |

Repeat those four rows indefinitely. The address is a property of
the two samples inside each visit. The proof concerns neither a
changing permanent period nor a detector for universal computation.

## Acting on the outgoing register

The selected strip is restored through the cell immediately before
the target. A following hold preserves the actual target bit for one
full visit, with a known phase on each intermediate tick. This works
at both addresses, regardless of what happened before the strip was
restored.

The same complement pulse has different effects at the two addresses.
The following times are measured from the start of that pulse.

| Previously selected address | Action on the outgoing register |
| ---: | --- |
| 87867 | At tick 14798 its value is the complement of the bit at pulse start. |
| 229338 | Its guard goes high at tick 85533. At tick 85534 the new bit is the complement of the other incoming control. The old register bit has no effect. |

Before those arrivals the old bit remains readable up to phase.
A single observation of the memory bit at the preceding visit tells
which operation applies. Neither operation requires observation to
execute it. The near complement is a contact result. It need not
survive the later switch to the far address.

The reason for the difference is parity. The pulse's leading change
starts at ray 58271 and moves two rays per tick. It reaches the near
target directly but reaches the far target's guard. In the latter
case a high middle input to Rule 30 erases the dependence on the old
target. The two incoming controls are independent of that target.

## Clock and proof

Toggle mask 0x35ff starting at ray 58258 on a reference row. The
histories of rays 58271 and 58272 over the next 32 ticks give the
complement waveform. With either memory input the 14 intervening
cells recover and the memory bit inverts. This calculation defines
the waveform during **encoding**. The actual orbit uses a single
initial row obtained by the inverse pair construction. No cells are
edited later.

To see why the data never disappear, compare the rows of two runs
from tick 3. All lower rays agree. If ray 58287 also agreed at some
tick, the two prefixes would have to agree forever. At each later
visit the two opposite computed answers are still opposite. This
contradiction proves the all-tick readout, without an exhaustive
simulation of the intervals between visits.

* [reset and samePort](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLive.lean#L19) check the complement.
  [fixed and two](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveLoop.lean#L22) give the common tail and
  literal pins. [initialGate and launch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveGate.lean#L29)
  connect the NOR to the first visit.
* [every and actual](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveRun.lean#L41) prove the induction.
  [stagedAt and retains](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveTarget.lean#L15) cover both targets.
* [front and beforeArrival](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveFront.lean#L35) track the
  disturbance. [short, long and erased](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveContact.lean#L34)
  prove the individual operations.
* [readable and raw](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveStorage.lean#L39) give the all-tick
  interpretation. [controls, fromGate and separates](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveResult.lean#L19)
  show the computed bit selecting the actions on one orbit.

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live.py) checks all four input pairs.
It samples every memory tick in eight compressed contacts, then runs
two visits at a shorter **numerical** cadence of 360,000 ticks, a
32-tick hold and the next contact. The same finite western patch is
used for all four inputs, which have blank eastern tails. The Lean
theorem uses the longer interval and the infinite periodic source.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live
```

The current bit steers a recurring choice, but no value read from
the farther registers can feed the lower port in this frame. The
construction still needs a way to use freshly computed results to
control further access to an unbounded store.
