# Feedback and delayed decisions in a five-rule queue

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Three commands selected by two changing operands](shunt/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find BOBBIN_SHUNT
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Which five-rule inputs could carry a universal program?](alarm_bound/README.md) | — | [Open](../../Rule30/BobbinAlarmBound.lean "Rule30.BobbinAlarmBound") |
| [A returned X and the limits of the five-rule receiver](board/README.md) | [bobbin_board.py](board/bobbin_board.py) | [1 of 14](../../Rule30/BobbinBoardReturn.lean "Rule30.BobbinBoardReturn") |
| [A 25-position clock on the original five-rule tape](cascade/README.md) | [bobbin_cascade.py](cascade/bobbin_cascade.py) | [1 of 6](../../Rule30/BobbinCascadeCycle.lean "Rule30.BobbinCascadeCycle") |
| [One stationary word detects changes to many pending writes](chorus/README.md) | — | [1 of 6](../../Rule30/BobbinChorusSignal.lean "Rule30.BobbinChorusSignal") |
| [A generated high carries the answer to a fixed detector](contact/README.md) | [bobbin_contact.py](contact/bobbin_contact.py) | [1 of 7](../../Rule30/BobbinContactResult.lean "Rule30.BobbinContactResult") |
| [A stationary alarm that reads through the returning head](crossing/README.md) | [bobbin_crossing.py](crossing/bobbin_crossing.py) | [1 of 7](../../Rule30/BobbinCrossingResult.lean "Rule30.BobbinCrossingResult") |
| [Three generated highs reach the same stationary alarm](echo/README.md) | [bobbin_echo.py](echo/bobbin_echo.py) | [1 of 7](../../Rule30/BobbinEchoResult.lean "Rule30.BobbinEchoResult") |
| [Off-schedule computations on the five-phase Rule 30 queue](guard/README.md) | [bobbin_guard.py](guard/bobbin_guard.py) | [1 of 16](../../Rule30/BobbinGuardBand.lean "Rule30.BobbinGuardBand") |
| [A delayed decision on the five-rule cyclic tag system](hinge/README.md) | [bobbin_hinge.py](hinge/bobbin_hinge.py) | [1 of 15](../../Rule30/BobbinHingeResult.lean "Rule30.BobbinHingeResult") |
| [Comparing two strings and expanding their differences](lace/README.md) | [bobbin_lace.py](lace/bobbin_lace.py) | [1 of 7](../../Rule30/BobbinLaceHead.lean "Rule30.BobbinLaceHead") |
| [A generated queue head and unbounded growth](lace_mark/README.md) | [bobbin_lace_mark.py](lace_mark/bobbin_lace_mark.py) | [1 of 13](../../Rule30/BobbinLaceMarkCell.lean "Rule30.BobbinLaceMarkCell") |
| [A register follows each head of a terminating comparison](lace_port/README.md) | [bobbin_lace_port.py](lace_port/bobbin_lace_port.py) | [1 of 7](../../Rule30/BobbinLacePortMap.lean "Rule30.BobbinLacePortMap") |
| [What can steer the stationary six-site register?](lanes/README.md) | [bobbin_lanes.py](lanes/bobbin_lanes.py) | [1 of 14](../../Rule30/BobbinLanesTable.lean "Rule30.BobbinLanesTable") |
| [Limits on retained unary registers in the five-rule FIFO](logic_affine/README.md) | [bobbin_logic_affine.py](logic_affine/bobbin_logic_affine.py) | [Open](../../Rule30/BobbinLogicAffineRate.lean "Rule30.BobbinLogicAffineRate") |
| [How fast can five rules copy the eight-rule queue?](logic_blocks/README.md) | [bobbin_logic_blocks.py](logic_blocks/bobbin_logic_blocks.py) | [1 of 13](../../Rule30/DoubleRelayBobbinTrackFixed.lean "Rule30.DoubleRelayBobbinTrackFixed") |
| [All finite phase actions of the five rules](logic_branch/README.md) | [bobbin_logic_branch.py](logic_branch/bobbin_logic_branch.py) | [1 of 10](../../Rule30/ForwardLoomBobbinFifo.lean "Rule30.ForwardLoomBobbinFifo") |
| [Any five successor queues, selected by a fresh count](logic_dial/README.md) | [bobbin_logic_dial.py](logic_dial/bobbin_logic_dial.py) | [1 of 10](../../Rule30/BobbinLogicDialSource.lean "Rule30.BobbinLogicDialSource") |
| [Whole-queue simulation at 110 sweeps per command](logic_digits/README.md) | [bobbin_logic_digits.py](logic_digits/bobbin_logic_digits.py) | [1 of 11](../../Rule30/BobbinLogicDigitsSource.lean "Rule30.BobbinLogicDigitsSource") |
| [Keeping the descendants of the original input](logic_energy/README.md) | [bobbin_logic_energy.py](logic_energy/bobbin_logic_energy.py) | [1 of 15](../../Rule30/BobbinLogicEnergy.lean "Rule30.BobbinLogicEnergy") |
| [One generated high for any two-bit truth table](logic_gate/README.md) | [bobbin_logic_gate.py](logic_gate/bobbin_logic_gate.py) | [1 of 4](../../Rule30/BobbinLogicGateSource.lean "Rule30.BobbinLogicGateSource") |
| [One input bit selects an exact successor queue](logic_memory/README.md) | [bobbin_logic_memory.py](logic_memory/bobbin_logic_memory.py) | [1 of 3](../../Rule30/BobbinLogicMemoryResult.lean "Rule30.BobbinLogicMemoryResult") |
| [A clock, a one-bit signal and a five-way branch](logic_pendulum/README.md) | [bobbin_logic_pendulum.py](logic_pendulum/bobbin_logic_pendulum.py) | [1 of 8](../../Rule30/BobbinLogicPendulumCases.lean "Rule30.BobbinLogicPendulumCases") |
| [A five-way read with one copy of every operand](logic_quotient/README.md) | [bobbin_logic_quotient.py](logic_quotient/bobbin_logic_quotient.py) | [1 of 8](../../Rule30/BobbinLogicQuotientSource.lean "Rule30.BobbinLogicQuotientSource") |
| [Reading a repetition count at the optimal rate](logic_radix/README.md) | [bobbin_logic_radix.py](logic_radix/bobbin_logic_radix.py) | [1 of 11](../../Rule30/BobbinLogicRadixSix.lean "Rule30.BobbinLogicRadixSix") |
| [Regenerating two counters and branching on a fresh sum](logic_reel/README.md) | [bobbin_logic_reel.py](logic_reel/bobbin_logic_reel.py) | [1 of 11](../../Rule30/BobbinLogicReelSource.lean "Rule30.BobbinLogicReelSource") |
| [A two-phase program store with one release command](logic_return/README.md) | [bobbin_logic_return.py](logic_return/bobbin_logic_return.py) · [bobbin_logic_return_adder.py](logic_return/bobbin_logic_return_adder.py) · [bobbin_logic_return_anchor.py](logic_return/bobbin_logic_return_anchor.py) · [bobbin_logic_return_broadcast.py](logic_return/bobbin_logic_return_broadcast.py) · [bobbin_logic_return_channel.py](logic_return/bobbin_logic_return_channel.py) · [bobbin_logic_return_cover.py](logic_return/bobbin_logic_return_cover.py) · [bobbin_logic_return_gate.py](logic_return/bobbin_logic_return_gate.py) · [bobbin_logic_return_index.py](logic_return/bobbin_logic_return_index.py) · [bobbin_logic_return_latch.py](logic_return/bobbin_logic_return_latch.py) · [bobbin_logic_return_normal.py](logic_return/bobbin_logic_return_normal.py) · [bobbin_logic_return_odometer.py](logic_return/bobbin_logic_return_odometer.py) · [bobbin_logic_return_power.py](logic_return/bobbin_logic_return_power.py) · [bobbin_logic_return_program.py](logic_return/bobbin_logic_return_program.py) · [bobbin_logic_return_race.py](logic_return/bobbin_logic_return_race.py) · [bobbin_logic_return_reusable.py](logic_return/bobbin_logic_return_reusable.py) · [bobbin_logic_return_transfer.py](logic_return/bobbin_logic_return_transfer.py) · [bobbin_logic_return_word.py](logic_return/bobbin_logic_return_word.py) | [1 of 10](../../Rule30/BobbinLogicReturn.lean "Rule30.BobbinLogicReturn") |
| [A quadratic cost on every nonhalting two-counter input](logic_stream/README.md) | [bobbin_logic_stream.py](logic_stream/bobbin_logic_stream.py) | [1 of 15](../../Rule30/DoubleRelayBobbinTrackFixed.lean "Rule30.DoubleRelayBobbinTrackFixed") |
| [Six Rule 30 sites and a returning five-rule test](loop/README.md) | [bobbin_loop.py](loop/bobbin_loop.py) | [1 of 10](../../Rule30/BobbinLoopResult.lean "Rule30.BobbinLoopResult") |
| [A returning head, a growing queue and an alarm](orbit/README.md) | [bobbin_orbit.py](orbit/bobbin_orbit.py) | [1 of 7](../../Rule30/BobbinOrbitResult.lean "Rule30.BobbinOrbitResult") |
| [How many stored bits influence the next update?](parity/README.md) | [bobbin_parity.py](parity/bobbin_parity.py) | [1 of 8](../../Rule30/BobbinParityLive.lean "Rule30.BobbinParityLive") |
| [A newborn tap controls a real 01 alarm](pin/README.md) | [bobbin_pin.py](pin/bobbin_pin.py) | [1 of 13](../../Rule30/BobbinPinSimulation.lean "Rule30.BobbinPinSimulation") |
| [A finite test for repeating high commands](pops/README.md) | [bobbin_pops.py](pops/bobbin_pops.py) | [1 of 3](../../Rule30/BobbinPopsResult.lean "Rule30.BobbinPopsResult") |
| [The last chance to change the alarm](reach/README.md) | [bobbin_reach.py](reach/bobbin_reach.py) | [1 of 6](../../Rule30/BobbinReachResult.lean "Rule30.BobbinReachResult") |
| [A returned head can change the alarm at every active trial](relay/README.md) | [bobbin_relay.py](relay/bobbin_relay.py) · [bobbin_relay_bank.py](relay/bobbin_relay_bank.py) · [bobbin_relay_bus.py](relay/bobbin_relay_bus.py) · [bobbin_relay_counter.py](relay/bobbin_relay_counter.py) · [bobbin_relay_fold.py](relay/bobbin_relay_fold.py) · [bobbin_relay_four.py](relay/bobbin_relay_four.py) · [bobbin_relay_pages.py](relay/bobbin_relay_pages.py) · [bobbin_relay_rail.py](relay/bobbin_relay_rail.py) · [bobbin_relay_rail_count.py](relay/bobbin_relay_rail_count.py) · [bobbin_relay_rail_fifteen.py](relay/bobbin_relay_rail_fifteen.py) · [bobbin_relay_rail_growth.py](relay/bobbin_relay_rail_growth.py) · [bobbin_relay_rail_hidden.py](relay/bobbin_relay_rail_hidden.py) · [bobbin_relay_rail_profile.py](relay/bobbin_relay_rail_profile.py) · [bobbin_relay_rail_reenter.py](relay/bobbin_relay_rail_reenter.py) · [bobbin_relay_rail_stack.py](relay/bobbin_relay_rail_stack.py) · [bobbin_relay_rec.py](relay/bobbin_relay_rec.py) · [bobbin_relay_shadow.py](relay/bobbin_relay_shadow.py) | [1 of 5](../../Rule30/BobbinRelaySource.lean "Rule30.BobbinRelaySource") |
| [Five rules, three generated decisions and delayed raw readback](seam/README.md) | [bobbin_seam.py](seam/bobbin_seam.py) | [1 of 11](../../Rule30/BobbinSeamResult.lean "Rule30.BobbinSeamResult") |
| [Three commands selected by two changing operands](shunt/README.md) | [bobbin_shunt.py](shunt/bobbin_shunt.py) | [1 of 9](../../Rule30/BobbinShuntCycle.lean "Rule30.BobbinShuntCycle") |
| [Two distant writes can redirect one fixed alarm](station/README.md) | [bobbin_station.py](station/bobbin_station.py) · [flight.py](station/flight.py) | [1 of 8](../../Rule30/BobbinStationResult.lean "Rule30.BobbinStationResult") |
| [Arbitrarily many generated records reach one fixed alarm](station_array/README.md) | [bobbin_station_array.py](station_array/bobbin_station_array.py) | [1 of 12](../../Rule30/BobbinStationArrayResult.lean "Rule30.BobbinStationArrayResult") |
| [A running OR and its complete sequence of selected highs](station_fold/README.md) | [bobbin_station_fold.py](station_fold/bobbin_station_fold.py) | [1 of 9](../../Rule30/ForwardLoomBobbinExactResult.lean "Rule30.ForwardLoomBobbinExactResult") |
| [Counting generated heads twice on the five-rule queue](tally/README.md) | [bobbin_tally.py](tally/bobbin_tally.py) | [1 of 7](../../Rule30/BobbinTallyResult.lean "Rule30.BobbinTallyResult") |
| [A recurring NOR gate on a growing five-rule queue](trit/README.md) | [bobbin_trit.py](trit/bobbin_trit.py) | [1 of 15](../../Rule30/BobbinTritResult.lean "Rule30.BobbinTritResult") |
| [A changing carry on the five-rule queue with a fixed alarm](weft/README.md) | [bobbin_weft.py](weft/bobbin_weft.py) | [1 of 18](../../Rule30/BobbinWeftResult.lean "Rule30.BobbinWeftResult") |
| [A new population addition on every sweep](wheel/README.md) | [bobbin_wheel.py](wheel/bobbin_wheel.py) | [1 of 8](../../Rule30/BobbinWheelResult.lean "Rule30.BobbinWheelResult") |
