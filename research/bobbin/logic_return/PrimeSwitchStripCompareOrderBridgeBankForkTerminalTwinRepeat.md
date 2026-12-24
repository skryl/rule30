# Reusing the same two distant addresses indefinitely

The [twin outlets](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwin.md)
at rays **87867** and **229338** can be selected again and again on
one unmodified Rule 30 orbit. One cyclic program reads the two input
bits, visits the far outlet twice, then the near one twice, and
repeats the last four visits forever. A ray numbered j is the cell
at position j − t at tick t.

The program is fixed before the run. Arbitrary finite command lists
also work on blank backgrounds. The two independently variable
data bits do not alter the command stream. This distinction matters
for an autonomous computer that needs to choose its own next instruction.

## One instruction

The commands hold, set one or set zero act on the stored bit Q at ray
58287. Each begins with a 32-tick pulse on two rays, 58271 and 58272.
The three possible pulse shapes can be generated from a common reference
by toggling neither, the first or the second of those two initial cells.
After 32 ticks all 14 intermediate cells 58273 through 58286 return to
their starting values. Cell 58287 holds the new Q.

A return interval follows. At 2,736,848 and 2,736,864 ticks from the
instruction start, compare the two actual rows beginning at ray 58287.
The **first differing ray** is determined exactly by Q.

| Q | First difference | Near address at ticks 2,736,849 and 2,736,850 |
| ---: | ---: | --- |
| 0 | 87867 | Hold the previous value, then invert |
| 1 | 229338 | Write zero twice |

When Q is high, the far address inverts at tick 2,736,855. At the
end of the interval all 14 intermediate cells have again returned
to their starting phase. The same controller can start its next
instruction from the Q it just produced. These are sampled comparisons
within each instruction. A single permanent first period-doubling
address on an entire orbit cannot be reassigned in this sense.

## A second literal bit

Put D at ray 87867 with a fixed intervening strip. A first hold
produces NOR(Q,D) there at tick 2,736,849. The next tick gives
(¬Q) AND D, also present at the end of the instruction. For Q = 0
the original D remains readable up to a fixed phase throughout.
For Q = 1 the bit is cleared.

Any visit finishing with Q = 0 restores the near strip through 87866.
A following hold therefore preserves the **actual** bit then at 87867
across the entire next instruction, even after an arbitrary earlier
history of visits. A switch from high to low makes no promise to
recover a value that was cleared.

## How the input is prepared

For a desired pair of adjacent ray histories a(t), b(t), the history
one ray to their west must satisfy

```text
prior(t) = b(t + 1) XOR (a(t) OR b(t)).
```

Iterate that identity during encoding and take the time-zero row.
The ordinary Rule 30 update then produces every required pulse.
No cells are changed during execution.

* A k-command finite run has a patch from 58273 − 2 × 2736864 × k
  through 87867 between blank backgrounds. Its construction depends
  only on those k commands and the two input bits.
* For a k-command cycle, every pair encountered in the inverse
  calculation is periodic in time with period P = 2736864 × k.
  There are at most 2^(2P) such pairs. A repeated pair makes the
  western spatial tail periodic, with preperiod plus period at most
  that bound. The eastern background is blank. Only the two literal
  pins change between the four inputs to the same cycle. This
  construction can be extremely large even for a short cycle.
* The explicit four-command cycle is hold, set one, hold, set zero.
  Its fixed backgrounds support all four data choices. Changing the
  cycle can change the western background.

## Lean and replay

* [reset and untouched](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeat.lean#L24) certify all six local
  command and old-bit combinations.
* [reload and repeatable](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatCycle.lean#L49) use only the port
  histories and 15 interior cells. [visit](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatRun.lean#L69)
  proves the induction over command boundaries.
* [produced](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatSource.lean#L53),
  [backPeriodic](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatPeriodic.lean#L34) and
  [common](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatData.lean#L45) establish the source and exteriors.
  [determined and execute](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatFinite.lean#L33) cover finite runs.
* [raw](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatKeep.lean#L56) proves readability on every tick.
  [interaction](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatOperand.lean#L46) proves the two-input
  gate. [switches and initialTest](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatSwitch.lean#L59)
  concern one explicit cyclic program.
* The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat.py) tests 54 three-command contacts
  with the waiting intervals omitted. It also constructs one finite initial
  patch for five full visits on a shorter **numerically checked**
  cadence of 360,000 ticks each. Each visit checks both ends of the
  controller interval, the entire comparison through the selected
  address and the near output. This run uses Q = D = 0.
  Set the replay slot to `SPAN` to use
  the conservative formal timing.

```sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat
```

The switch demonstrates indefinite reuse on periodic backgrounds.
The readout can affect later, higher-numbered rays. Its own earlier
input port cannot receive that readout because of the causal direction
in this frame. It remains open how to keep unbounded live data and use
a computed result to choose successive commands.
