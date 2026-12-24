# What can unbounded reads reveal about the input?

Fix the [39-cell controller](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWait.md). Vary the initial
western data, including arbitrarily long finite inputs. There is a
restriction on using the resulting reads to recognize a program halt.

**If read delays are unbounded, every finite event seen from a launch
on one such input also occurs on every other such input.** If instead
there is a uniform bound on the delays, the sequence of addresses,
comparisons and a fixed number of additional memory cells is periodic.

The first statement allows a different finite observation size for
each positive occurrence. The observation must use the same rule at
every launch, without an external launch index. For instance, one may
wait for the first falling receiver, measure its address, and test
the comparison produced there. An event requiring silence forever
has no such finite witness.

## Two cases

1. **Arbitrarily long waits.** Every finite prefix of the western
   data is a prefix from some launch of the blank seed. Conversely
   every blank-seed prefix appears on the input. This describes
   membership in the orbit closure. For any fixed depth D and time
   horizon T, a *single* phase shift matches all future launches
   through T on the whole region at and east of the left-moving
   ray starting at depth D. The phase can depend on D and T.
2. **A blocked threshold T.** All addresses are at most 2T. If a test
   can use w cells farther west than the address, the first
   2^(2T + w) launches decide whether it ever succeeds, provided its
   evaluation on a single launch is decidable.

Here a read test needs a marker, and every positive result is
determined by the initial data through that marker plus w cells
on the launch row, including the entire region to their east.
The comparison itself needs just one additional cell.

## A common bound from one witness

Suppose a read test succeeds at launch n on the blank seed. Choose T
large enough that its witness fits within 2T western cells. The
first **max(2^count(T) + n, 2^(2T + w))** launches suffice to decide
occurrence on *any* input. The count is the number of generated ranks
at depth at most 2T. Either a launch waits through T within the first
2^count(T) launches and then reproduces that witness, or the threshold
is blocked. Both individual comparison levels have blank-seed witnesses.

These results leave open a test absent from the blank seed on inputs
with a finite but unknown wait bound. They also leave open an observer
that combines results across launches using additional state, or an
entirely different controller. No impossibility result for Rule 30
universality follows.

## Checks

- [Orbit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbit.lean) and [Event](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitEvent.lean)
  prove the orbit-closure criterion, causal strip agreement and
  equivalence of finite positive events.
- [Bound](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitBound.lean) proves the periodicity and finite
  search in the bounded case. [Witness](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitWitness.lean)
  proves the common bound. [Gate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitGate.lean) applies
  both arguments to the physical comparison.
- [Physical replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_orbit.py) checks four phase shifts with
  independent western tails and three blocked examples.
  Run `python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_orbit`.
