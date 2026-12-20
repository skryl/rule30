# Rule 30 dynamics, gates and small programs

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Finite Rule 30 dynamics and a queue example](rule30/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find RULE30
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Adding a countdown to a register](accumulator/README.md) | [accumulator.py](accumulator/accumulator.py) | [1 of 3](../../Rule30/Arithmetic.lean "Rule30.Arithmetic") |
| [Every four-cell action on one orbit](actions/README.md) | [actions.py](actions/actions.py) | [1 of 5](../../Rule30/ActionTable.lean "Rule30.ActionTable") |
| [Selector cells change when a register reads a command](addressing/README.md) | [addressed.py](addressing/addressed.py) | [1 of 4](../../Rule30/Crossing/Route.lean "Rule30.Crossing.Route") |
| [A tape that keeps growing after the program ends](append/README.md) | [recurrent_append.py](append/recurrent_append.py) | [1 of 7](../../Rule30/RecurrentAppendWord.lean "Rule30.RecurrentAppendWord") |
| [Growing storage and physical counter feedback](archive/README.md) | [archive.py](archive/archive.py) · [raw_counter.py](archive/raw_counter.py) | [1 of 5](../../Rule30/Archive.lean "Rule30.Archive") |
| [A three-state transducer and a growing clock in Rule 30](arithmetic/README.md) | — | [1 of 6](../../Rule30/Diagonal.lean "Rule30.Diagonal") |
| [Two writes to the same pair and a return to the next gate](bank/README.md) | [recurrent_bank.py](bank/recurrent_bank.py) | [1 of 7](../../Rule30/Crossing/Feedback.lean "Rule30.Crossing.Feedback") |
| [Reading the whole sequence of writes at one time](bank_snapshots/README.md) | — | [1 of 4](../../Rule30/Crossing/BankSpacing.lean "Rule30.Crossing.BankSpacing") |
| [How far the eight-tick alarm reaches](beat_reach/README.md) | [beat_reach.py](beat_reach/beat_reach.py) | [1 of 4](../../Rule30/BeatReach.lean "Rule30.BeatReach") |
| [When the period-80 receiver stays quiet](beat_wake/README.md) | [beat_wake.py](beat_wake/beat_wake.py) | [1 of 6](../../Rule30/BeatWakeResult.lean "Rule30.BeatWakeResult") |
| [When can blocks act as memory cells?](block_codes/README.md) | [block_codes.py](block_codes/block_codes.py) | [1 of 11](../../Rule30/BlockFactor.lean "Rule30.BlockFactor") |
| [Exact exterior classes for six short inputs](boundary_search/README.md) | [boundary_search.py](boundary_search/boundary_search.py) | — |
| [Four limits on Rule 30 computer designs](bounds/README.md) | — | [1 of 9](../../Rule30/Plan/OtherAlarm.lean "Rule30.Plan.OtherAlarm") |
| [A loop of conditional tests](branches/README.md) | [branch.py](branches/branch.py) | [1 of 4](../../Rule30/Branch.lean "Rule30.Branch") |
| [Stationary capture of generated candidates](capture/README.md) | [capture.py](capture/capture.py) · [wide_capture.py](capture/wide_capture.py) | [Open](../../Rule30/CaptureLoops.lean "Rule30.CaptureLoops") |
| [A moving signal and a persistent NAND output](carrier/README.md) | [carrier.py](carrier/carrier.py) | — |
| [Can Rule 30's center eventually repeat?](center/README.md) | [center_certificate.py](center/center_certificate.py) | [1 of 9](../../Rule30/CenterAlternating.lean "Rule30.CenterAlternating") |
| [A computed selector that feeds the next crossing forever](chain/README.md) | [selector_chain.py](chain/selector_chain.py) | [1 of 6](../../Rule30/Crossing/Infinite.lean "Rule30.Crossing.Infinite") |
| [Packet widths and wire transitions](channel/README.md) | [channel.py](channel/channel.py) | — |
| [Reading a running count with a fixed 17-cell word](clock_limit/README.md) | [clock_limit.py](clock_limit/clock_limit.py) | [1 of 8](../../Rule30/ClockLimitEffect.lean "Rule30.ClockLimitEffect") |
| [How much memory fits behind a timing gate?](clock_passage/README.md) | [clock_passage.py](clock_passage/clock_passage.py) | [1 of 2](../../Rule30/ClockPassage.lean "Rule30.ClockPassage") |
| [A zero test that controls the next arithmetic operation](clock_pipeline/README.md) | [clock_pipeline.py](clock_pipeline/clock_pipeline.py) | [1 of 7](../../Rule30/ClockPipelineArithmetic.lean "Rule30.ClockPipelineArithmetic") |
| [Conditional arithmetic without a last stage](clock_recurrence/README.md) | [clock_recurrence.py](clock_recurrence/clock_recurrence.py) | [1 of 8](../../Rule30/ClockRecurrenceLimit.lean "Rule30.ClockRecurrenceLimit") |
| [A pulse selects a stored bit and drives a fixed alarm](clock_selector/README.md) | [certificates.py](clock_selector/certificates.py) · [clock_selector.py](clock_selector/clock_selector.py) | [1 of 8](../../Rule30/ClockSelectorRelay.lean "Rule30.ClockSelectorRelay") |
| [Period-17 gates and a delayed NAND link](clock_tiles/README.md) | [clock_tiles.py](clock_tiles/clock_tiles.py) · [nand_link.py](clock_tiles/nand_link.py) | [1 of 5](../../Rule30/ClockTiles.lean "Rule30.ClockTiles") |
| [A clock that can control another instruction](clocks/README.md) | [clock4.py](clocks/clock4.py) · [phase_latch.py](clocks/phase_latch.py) | [1 of 6](../../Rule30/PhaseLatch.lean "Rule30.PhaseLatch") |
| [Registers that change during a countdown](control/README.md) | [counter_program.py](control/counter_program.py) · [toffoli_countdown.py](control/toffoli_countdown.py) | [1 of 2](../../Rule30/ToffoliCountdown.lean "Rule30.ToffoliCountdown") |
| [Which words can distinguish a halt?](cook/README.md) | [cook.py](cook/cook.py) | [1 of 5](../../Rule30/CookScene.lean "Rule30.CookScene") |
| [Can a repeating clock screen out false alarms?](cook_clock/README.md) | [cook_clock.py](cook_clock/cook_clock.py) | [1 of 3](../../Rule30/CookClockPair.lean "Rule30.CookClockPair") |
| [What if the moving detector remembers its readings?](cook_monitor/README.md) | [cook_monitor.py](cook_monitor/cook_monitor.py) | [1 of 3](../../Rule30/CookMonitor.lean "Rule30.CookMonitor") |
| [Two countdowns, one three-state program](counted/README.md) | [counted.py](counted/counted.py) · [wire.py](counted/wire.py) | [1 of 9](../../Rule30/CountedCells.lean "Rule30.CountedCells") |
| [Two copies from a finite Rule 30 seed](counter/README.md) | [fanout.py](counter/fanout.py) | [1 of 5](../../Rule30/Fanout.lean "Rule30.Fanout") |
| [A generated AND chooses two storage addresses](counter_branch/README.md) | [counter_branch.py](counter_branch/counter_branch.py) | [1 of 7](../../Rule30/CounterBranchSelect.lean "Rule30.CounterBranchSelect") |
| [Different inputs change every higher counter digit](counter_spread/README.md) | [counter_spread.py](counter_spread/counter_spread.py) | [1 of 11](../../Rule30/CounterSpreadWord.lean "Rule30.CounterSpreadWord") |
| [Two coupled writable registers in 42 cells](coupled/README.md) | [coupled.py](coupled/coupled.py) | [1 of 2](../../Rule30/CoupledCPU.lean "Rule30.CoupledCPU") |
| [A growing array of two-input gates](coupled_read/README.md) | [recurrent_couple.py](coupled_read/recurrent_couple.py) | [1 of 7](../../Rule30/RecurrentCoupleDense.lean "Rule30.RecurrentCoupleDense") |
| [A computed bit becomes a moving register's next instruction](crossing/README.md) | [crossing.py](crossing/crossing.py) | [1 of 2](../../Rule30/Crossing/Array.lean "Rule30.Crossing.Array") |
| [What a diagonal scan can remember](diagonal_blocks/README.md) | — | [1 of 5](../../Rule30/Diagonal.lean "Rule30.Diagonal") |
| [A written digit controls the next borrow](diamond/README.md) | [diamond.py](diamond/diamond.py) | [1 of 16](../../Rule30/DiamondBatch.lean "Rule30.DiamondBatch") |
| [A unique final one for any marked cyclic tag system](drain/README.md) | [drain.py](drain/drain.py) | [1 of 13](../../Rule30/DrainCompiled.lean "Rule30.DrainCompiled") |
| [Two writable bits on one Rule 30 orbit](dual/README.md) | [dual.py](dual/dual.py) | [1 of 18](../../Rule30/Dual.lean "Rule30.Dual") |
| [Two passes over independently chosen pairs](dual_tape/README.md) | [recurrent_dual.py](dual_tape/recurrent_dual.py) | [1 of 7](../../Rule30/RecurrentDualWrite.lean "Rule30.RecurrentDualWrite") |
| [All four-state automata on the same clock](duet_clock/README.md) | [duet_clock.py](duet_clock/duet_clock.py) | [Open](../../Rule30/DuetDirect.lean "Rule30.DuetDirect") |
| [Reusing a written cell in an unbounded chain](dyadic_chain/README.md) | [dyadic_chain.py](dyadic_chain/dyadic_chain.py) | [1 of 11](../../Rule30/DyadicLink.lean "Rule30.DyadicLink") |
| [A second write at every new address](echo_archive/README.md) | [echo_archive.py](echo_archive/echo_archive.py) | — |
| [A NAND cell chooses both inputs of the next gate](echo_path/README.md) | [echo_path.py](echo_path/echo_path.py) | [Open](../../Rule30/Crossing.lean "Rule30.Crossing") |
| [Three raw bits return at three times the spacing](edge_train/README.md) | [edge_train.py](edge_train/edge_train.py) | [1 of 4](../../Rule30/EdgeTrainEdit.lean "Rule30.EdgeTrainEdit") |
| [Bounded searches and performance comparisons](experiments/README.md) | [experiments.py](experiments/experiments.py) | — |
| [Can Rule 30 read a bit it just wrote?](feedback/README.md) | [feedback.py](feedback/feedback.py) · [stationary.py](feedback/stationary.py) | [Open](../../Rule30/FixedQueue.lean "Rule30.FixedQueue") |
| [A copied operand controls a temporary write](fetch/README.md) | [fetch.py](fetch/fetch.py) | [Open](../../Rule30/FetchReuse.lean "Rule30.FetchReuse") |
| [Arbitrary Boolean formulas from individual input cells](five_pulse/README.md) | [five_pulse.py](five_pulse/five_pulse.py) | [1 of 3](../../Rule30/FiveFormula.lean "Rule30.FiveFormula") |
| [A computed bit selects the direction of a Rule 30 register](fork_loop/README.md) | [fork_loop.py](fork_loop/fork_loop.py) | [1 of 4](../../Rule30/ForkPlan.lean "Rule30.ForkPlan") |
| [Four decrements on the same digits](four/README.md) | [four.py](four/four.py) | [1 of 6](../../Rule30/FourStream.lean "Rule30.FourStream") |
| [A growing word feeds reusable registers](fresh_storage/README.md) | [fresh.py](fresh_storage/fresh.py) | [1 of 9](../../Rule30/FreshDemo.lean "Rule30.FreshDemo") |
| [A word stored in the delay of a Rule 30 pulse](grid_delay/README.md) | [grid_delay.py](grid_delay/grid_delay.py) · [grid_drift.py](grid_delay/grid_drift.py) · [grid_order.py](grid_delay/grid_order.py) · [grid_receiver.py](grid_delay/grid_receiver.py) · [grid_running.py](grid_delay/grid_running.py) · [grid_serial.py](grid_delay/grid_serial.py) · [grid_tape.py](grid_delay/grid_tape.py) | [1 of 10](../../Rule30/GridDelayOrderPath.lean "Rule30.GridDelayOrderPath") |
| [A generated bit chooses where a fresh input acts](grid_feedback/README.md) | [grid_feedback.py](grid_feedback/grid_feedback.py) · [grid_feedback_search.py](grid_feedback/grid_feedback_search.py) | [1 of 6](../../Rule30/GridFeedbackProgram.lean "Rule30.GridFeedbackProgram") |
| [A four-input program followed by two more writes](grid_logic/README.md) | [grid_logic.py](grid_logic/grid_logic.py) · [grid_logic_search.py](grid_logic/grid_logic_search.py) | [1 of 7](../../Rule30/GridLogicCascade.lean "Rule30.GridLogicCascade") |
| [One fixed test for two interleaved records](grid_memory/README.md) | [grid_memory.py](grid_memory/grid_memory.py) | [1 of 7](../../Rule30/GridMemoryArrival.lean "Rule30.GridMemoryArrival") |
| [How much of an old tape reaches a later decision?](grid_product/README.md) | [grid_product.py](grid_product/grid_product.py) | [Open](../../Rule30/GridProductPipeline.lean "Rule30.GridProductPipeline") |
| [A record controls repeated writes at fixed sites](grid_revisit/README.md) | [grid_revisit.py](grid_revisit/grid_revisit.py) · [grid_revisit_bank.py](grid_revisit/grid_revisit_bank.py) · [grid_revisit_cell.py](grid_revisit/grid_revisit_cell.py) · [grid_revisit_fork.py](grid_revisit/grid_revisit_fork.py) · [grid_revisit_loop.py](grid_revisit/grid_revisit_loop.py) · [grid_revisit_odometer.py](grid_revisit/grid_revisit_odometer.py) · [grid_revisit_patch.py](grid_revisit/grid_revisit_patch.py) · [grid_revisit_phase.py](grid_revisit/grid_revisit_phase.py) · [grid_revisit_phase_alarm.py](grid_revisit/grid_revisit_phase_alarm.py) · [grid_revisit_phase_delay.py](grid_revisit/grid_revisit_phase_delay.py) · [grid_revisit_phase_delay_charge.py](grid_revisit/grid_revisit_phase_delay_charge.py) · [grid_revisit_phase_delay_jump.py](grid_revisit/grid_revisit_phase_delay_jump.py) · [grid_revisit_phase_delay_latch.py](grid_revisit/grid_revisit_phase_delay_latch.py) · [grid_revisit_phase_delay_latch_gate.py](grid_revisit/grid_revisit_phase_delay_latch_gate.py) · [grid_revisit_phase_delay_latch_proof.py](grid_revisit/grid_revisit_phase_delay_latch_proof.py) · [grid_revisit_phase_delay_latch_select.py](grid_revisit/grid_revisit_phase_delay_latch_select.py) · [grid_revisit_phase_delay_rank.py](grid_revisit/grid_revisit_phase_delay_rank.py) · [grid_revisit_phase_delay_rate.py](grid_revisit/grid_revisit_phase_delay_rate.py) · [grid_revisit_phase_delay_rate_proof.py](grid_revisit/grid_revisit_phase_delay_rate_proof.py) · [grid_revisit_phase_delay_read.py](grid_revisit/grid_revisit_phase_delay_read.py) · [grid_revisit_phase_delay_scan.py](grid_revisit/grid_revisit_phase_delay_scan.py) · [grid_revisit_phase_delay_sweep.py](grid_revisit/grid_revisit_phase_delay_sweep.py) · [grid_revisit_phase_fold.py](grid_revisit/grid_revisit_phase_fold.py) · [grid_revisit_phase_fork.py](grid_revisit/grid_revisit_phase_fork.py) · [grid_revisit_phase_fork_counter.py](grid_revisit/grid_revisit_phase_fork_counter.py) · [grid_revisit_phase_fork_counter_proof.py](grid_revisit/grid_revisit_phase_fork_counter_proof.py) · [grid_revisit_phase_fork_proof.py](grid_revisit/grid_revisit_phase_fork_proof.py) · [grid_revisit_phase_fork_wake.py](grid_revisit/grid_revisit_phase_fork_wake.py) · [grid_revisit_phase_fork_wake_half.py](grid_revisit/grid_revisit_phase_fork_wake_half.py) · [grid_revisit_phase_fork_wake_half_proof.py](grid_revisit/grid_revisit_phase_fork_wake_half_proof.py) · [grid_revisit_phase_fork_wake_proof.py](grid_revisit/grid_revisit_phase_fork_wake_proof.py) · [grid_revisit_phase_fork_xor.py](grid_revisit/grid_revisit_phase_fork_xor.py) · [grid_revisit_phase_fork_xor_proof.py](grid_revisit/grid_revisit_phase_fork_xor_proof.py) · [grid_revisit_phase_pair.py](grid_revisit/grid_revisit_phase_pair.py) · [grid_revisit_phase_wheel.py](grid_revisit/grid_revisit_phase_wheel.py) · [grid_revisit_phase_wheel_edit.py](grid_revisit/grid_revisit_phase_wheel_edit.py) · [grid_revisit_phase_wheel_hold.py](grid_revisit/grid_revisit_phase_wheel_hold.py) · [grid_revisit_phase_xor.py](grid_revisit/grid_revisit_phase_xor.py) · [grid_revisit_quart.py](grid_revisit/grid_revisit_quart.py) · [grid_revisit_receiver.py](grid_revisit/grid_revisit_receiver.py) · [grid_revisit_retention.py](grid_revisit/grid_revisit_retention.py) · [grid_revisit_station.py](grid_revisit/grid_revisit_station.py) · [grid_revisit_switch.py](grid_revisit/grid_revisit_switch.py) | [1 of 7](../../Rule30/GridRevisitDemo.lean "Rule30.GridRevisitDemo") |
| [A fixed Rule 30 listener and a reusable moving tape](grid_wire/README.md) | [grid_wire.py](grid_wire/grid_wire.py) | [1 of 9](../../Rule30/GridWireLimits.lean "Rule30.GridWireLimits") |
| [An indefinitely rewritten word on fixed periodic backgrounds](growing_word/README.md) | [diagonal.py](growing_word/diagonal.py) | [1 of 8](../../Rule30/PeriodicCommands.lean "Rule30.PeriodicCommands") |
| [Counts and spacings in a candidate periodic tail](high_notes/README.md) | — | [1 of 4](../../Rule30/Center.lean "Rule30.Center") |
| [Compare two distances in Rule 30](junction/README.md) | [junction.py](junction/junction.py) | [1 of 8](../../Rule30/JunctionStrip.lean "Rule30.JunctionStrip") |
| [Reading a recurring decision at one fixed site](lamp_column/README.md) | — | [1 of 4](../../Rule30/LampColumnTest.lean "Rule30.LampColumnTest") |
| [Three successive remote writes with a joint causal test](lamp_courier/README.md) | [lamp_courier.py](lamp_courier/lamp_courier.py) | [1 of 5](../../Rule30/LampCourierResult.lean "Rule30.LampCourierResult") |
| [Two writes, a stationary decision and a readable record](lamp_cross/README.md) | [cross_ranks.py](lamp_cross/cross_ranks.py) · [lamp_cross.py](lamp_cross/lamp_cross.py) | [1 of 10](../../Rule30/LampCrossResult.lean "Rule30.LampCrossResult") |
| [A generated register copy controls the next calculation](lamp_echo/README.md) | [lamp_echo.py](lamp_echo/lamp_echo.py) | [Open](../../Rule30/LampEchoAdder.lean "Rule30.LampEchoAdder") |
| [Tracing every late alarm to a change at site five](lamp_fifth/README.md) | [lamp_fifth.py](lamp_fifth/lamp_fifth.py) | [1 of 7](../../Rule30/LampFifthResult.lean "Rule30.LampFifthResult") |
| [Three returns from newly occupied storage](lamp_hop/README.md) | [lamp_hop.py](lamp_hop/lamp_hop.py) | [1 of 4](../../Rule30/LampHopResult.lean "Rule30.LampHopResult") |
| [A written bit reaches the alarm after two identical register writes](lamp_lag/README.md) | [lamp_lag.py](lamp_lag/lamp_lag.py) | [1 of 8](../../Rule30/LampLagResult.lean "Rule30.LampLagResult") |
| [Repeated feedback through a stationary Rule 30 alarm](lamp_loop/README.md) | [lamp_loop.py](lamp_loop/lamp_loop.py) · [loop_ranks.py](lamp_loop/loop_ranks.py) | [1 of 14](../../Rule30/LampLoopResult.lean "Rule30.LampLoopResult") |
| [A changing command both causes and prevents a stationary alarm](lamp_miss/README.md) | [lamp_miss.py](lamp_miss/lamp_miss.py) · [miss_ranks.py](lamp_miss/miss_ranks.py) | [1 of 4](../../Rule30/LampMissResult.lean "Rule30.LampMissResult") |
| [Two compulsory reports from a changing NAND register](lamp_nand/README.md) | [lamp_nand.py](lamp_nand/lamp_nand.py) | [1 of 9](../../Rule30/QuickMemory.lean "Rule30.QuickMemory") |
| [An XOR write behind every low return](lamp_rail/README.md) | [lamp_rail.py](lamp_rail/lamp_rail.py) | [Open](../../Rule30/LampRailResult.lean "Rule30.LampRailResult") |
| [A remote gate chooses where changed data will be reported](lamp_relay/README.md) | [lamp_relay.py](lamp_relay/lamp_relay.py) | [Open](../../Rule30/LampRelayResult.lean "Rule30.LampRelayResult") |
| [Recognizing a write that changes its source](lamp_renew/README.md) | [lamp_renew.py](lamp_renew/lamp_renew.py) | [1 of 9](../../Rule30/LampRenewWrite.lean "Rule30.LampRenewWrite") |
| [Follow a new write on every pass](lamp_spine/README.md) | [lamp_spine.py](lamp_spine/lamp_spine.py) · [spine_table.py](lamp_spine/spine_table.py) | [1 of 6](../../Rule30/LampSpineResult.lean "Rule30.LampSpineResult") |
| [A five-cell alarm for every three-input Boolean function](lamp_steer/README.md) | [lamp_steer.py](lamp_steer/lamp_steer.py) | [1 of 13](../../Rule30/QuickLibrarySteerGrowth.lean "Rule30.QuickLibrarySteerGrowth") |
| [A new write on every pass controls the eventual return](lamp_stop/README.md) | [bank.py](lamp_stop/bank.py) · [bank_decrement.py](lamp_stop/bank_decrement.py) · [bank_dual.py](lamp_stop/bank_dual.py) · [bank_high.py](lamp_stop/bank_high.py) · [bank_sift.py](lamp_stop/bank_sift.py) · [flash.py](lamp_stop/flash.py) · [instant.py](lamp_stop/instant.py) · [lamp_stop.py](lamp_stop/lamp_stop.py) · [loom.py](lamp_stop/loom.py) · [mask.py](lamp_stop/mask.py) · [octave.py](lamp_stop/octave.py) · [octave_compiler.py](lamp_stop/octave_compiler.py) · [octave_feedback.py](lamp_stop/octave_feedback.py) · [octave_half.py](lamp_stop/octave_half.py) · [octave_half_gate.py](lamp_stop/octave_half_gate.py) · [octave_half_replay.py](lamp_stop/octave_half_replay.py) · [octave_half_triad.py](lamp_stop/octave_half_triad.py) · [octave_lookup.py](lamp_stop/octave_lookup.py) · [octave_meter.py](lamp_stop/octave_meter.py) · [octave_meter_stream.py](lamp_stop/octave_meter_stream.py) · [octave_rank.py](lamp_stop/octave_rank.py) · [octave_rank_next.py](lamp_stop/octave_rank_next.py) · [octave_replay.py](lamp_stop/octave_replay.py) · [octave_timeout.py](lamp_stop/octave_timeout.py) · [octave_timeout_replay.py](lamp_stop/octave_timeout_replay.py) · [octave_wake_zero.py](lamp_stop/octave_wake_zero.py) · [octave_watch.py](lamp_stop/octave_watch.py) · [plate.py](lamp_stop/plate.py) · [records.py](lamp_stop/records.py) · [shuttle.py](lamp_stop/shuttle.py) · [spool.py](lamp_stop/spool.py) · [station.py](lamp_stop/station.py) · [station_board.py](lamp_stop/station_board.py) · [switch.py](lamp_stop/switch.py) | [1 of 9](../../Rule30/LampStopExample.lean "Rule30.LampStopExample") |
| [Two writes to one cell control a stationary alarm](lamp_twice/README.md) | [lamp_twice.py](lamp_twice/lamp_twice.py) | [1 of 7](../../Rule30/LampTwiceResult.lean "Rule30.LampTwiceResult") |
| [Spatial periods and the weight of a temporal cycle](lift_notes/README.md) | — | — |
| [A computed bit selects the next physical read](live_feedback/README.md) | [live_feedback.py](live_feedback/live_feedback.py) | [Open](../../Rule30/Crossing/EchoFeedback.lean "Rule30.Crossing.EchoFeedback") |
| [Four raw bits and 65,536 Boolean functions](lookup/README.md) | [lookup.py](lookup/lookup.py) | [1 of 4](../../Rule30/LookupData.lean "Rule30.LookupData") |
| [A one-bit loop that reads its own writes indefinitely](loop/README.md) | [loop.py](loop/loop.py) | [1 of 2](../../Rule30/Loop.lean "Rule30.Loop") |
| [Catching the positive-speed Rule 30 register](marker_track/README.md) | [marker_track.py](marker_track/marker_track.py) | [Open](../../Rule30/MarkerBitTrack.lean "Rule30.MarkerBitTrack") |
| [A 28-tick stored-target machine](mini/README.md) | [mini.py](mini/mini.py) | [1 of 12](../../Rule30/MiniLoad.lean "Rule30.MiniLoad") |
| [The same target receives a late nonlinear write](mini_contact/README.md) | [mini_contact.py](mini_contact/mini_contact.py) | [1 of 10](../../Rule30/MiniContacts.lean "Rule30.MiniContacts") |
| [Computed controls for a second write](nand_fuse/README.md) | [nand_fuse.py](nand_fuse/nand_fuse.py) | [1 of 11](../../Rule30/NandFuseInput.lean "Rule30.NandFuseInput") |
| [NAND selects between two preloaded commands](nand_pair/README.md) | [nand_pair.py](nand_pair/nand_pair.py) | [1 of 4](../../Rule30/NandArchive.lean "Rule30.NandArchive") |
| [A NAND store that reads a changed command again](nand_store/README.md) | [nand_store.py](nand_store/nand_store.py) | [1 of 5](../../Rule30/NandStore.lean "Rule30.NandStore") |
| [A second sweep reads and rewrites the first sweep's outputs](nand_sweeps/README.md) | [nand_sweeps.py](nand_sweeps/nand_sweeps.py) | [1 of 9](../../Rule30/NandLifetime.lean "Rule30.NandLifetime") |
| [Carrying a NOR answer through an infinite sequence of commands](nor_chain/README.md) | [nor_chain.py](nor_chain/nor_chain.py) | [1 of 6](../../Rule30/NorInfluence.lean "Rule30.NorInfluence") |
| [Simultaneous command updates with a computed selector](nor_dual/README.md) | [nor_dual.py](nor_dual/nor_dual.py) | [1 of 4](../../Rule30/NorContinue.lean "Rule30.NorContinue") |
| [A computed NOR answer selects a new destination](nor_handoff/README.md) | [nor_handoff.py](nor_handoff/nor_handoff.py) | [1 of 3](../../Rule30/NorHandoff.lean "Rule30.NorHandoff") |
| [A NOR result selects which command changes](nor_router/README.md) | [nor_router.py](nor_router/nor_router.py) | [1 of 8](../../Rule30/NorRouter.lean "Rule30.NorRouter") |
| [NOR writes and repeated reads on a one-site seed](nor_sweeps/README.md) | [nor_sweep.py](nor_sweeps/nor_sweep.py) | [1 of 9](../../Rule30/NorSweep.lean "Rule30.NorSweep") |
| [Reading a marked queue with one external counter](one_counter/README.md) | [one_counter.py](one_counter/one_counter.py) | [1 of 11](../../Rule30/OneClock.lean "Rule30.OneClock") |
| [Sampling one finite light cone](orbits/README.md) | [orbits.py](orbits/orbits.py) | — |
| [A programmable moving boundary](packet_diagonal/README.md) | [packet_diagonal.py](packet_diagonal/packet_diagonal.py) | [1 of 2](../../Rule30/PacketWindow.lean "Rule30.PacketWindow") |
| [Stored targets without a last record](packet_supply/README.md) | [packet_supply.py](packet_supply/packet_supply.py) | [1 of 7](../../Rule30/PacketSupplyLoad.lean "Rule30.PacketSupplyLoad") |
| [A stored target becomes the next operand](packet_target/README.md) | [packet_target.py](packet_target/packet_target.py) | [Open](../../Rule30/PacketTargetLast.lean "Rule30.PacketTargetLast") |
| [Programming Rule 30 with packets](packets/README.md) | [relay.py](packets/relay.py) · [relay_lean.py](packets/relay_lean.py) · [wire_machine_search.py](packets/wire_machine_search.py) | [1 of 3](../../Rule30/Packet.lean "Rule30.Packet") |
| [Recognizing silent passes with a shared dictionary](pass_search/README.md) | [pass_search.py](pass_search/pass_search.py) | — |
| [A signed register with a physical exit](phase_memory/README.md) | [phase_memory.py](phase_memory/phase_memory.py) | [1 of 6](../../Rule30/RulerExit.lean "Rule30.RulerExit") |
| [Stationary detectors for polynomial tests and conditional chains](polynomial_latch/README.md) | [polynomial_latch.py](polynomial_latch/polynomial_latch.py) | — |
| [A Rule 30 verifier for integer polynomials](polynomials/README.md) | [polynomial.py](polynomials/polynomial.py) | [1 of 2](../../Rule30/Polynomial.lean "Rule30.Polynomial") |
| [A NAND write selects a distant cell](port_remote/README.md) | [port_remote.py](port_remote/port_remote.py) | [1 of 12](../../Rule30/PortRemote.lean "Rule30.PortRemote") |
| [A recurring gate on a growing word](port_write/README.md) | [port_write.py](port_write/port_write.py) | [1 of 13](../../Rule30/PortWriteGateRun.lean "Rule30.PortWriteGateRun") |
| [Repeating logic gates in a 48-cell patch](programmable/README.md) | [programmable.py](programmable/programmable.py) | [Open](../../Rule30/Programmable.lean "Rule30.Programmable") |
| [A target gated by any number of raw switches](pulses/README.md) | [pulse_chain.py](pulses/pulse_chain.py) · [pulses.py](pulses/pulses.py) | [1 of 3](../../Rule30/Pulse.lean "Rule30.Pulse") |
| [A moving NOR chain selects one of two stored bits](radial_mux/README.md) | [radial_mux.py](radial_mux/radial_mux.py) | [1 of 2](../../Rule30/Quad/RadialMux.lean "Rule30.Quad.RadialMux") |
| [A single moving cell reads a whole register](ray_listen/README.md) | [ray_listen.py](ray_listen/ray_listen.py) | [1 of 10](../../Rule30/RayListenTape.lean "Rule30.RayListenTape") |
| [A gate that feeds itself and writes a second register](recurrent/README.md) | [recurrent.py](recurrent/recurrent.py) · [recurrent_flow.py](recurrent/recurrent_flow.py) | [1 of 10](../../Rule30/RecurrentFar.lean "Rule30.RecurrentFar") |
| [An eleven-cell patch grows a recurrent register](recurrent_boot/README.md) | [recurrent_boot.py](recurrent_boot/recurrent_boot.py) | [1 of 6](../../Rule30/RecurrentBoot.lean "Rule30.RecurrentBoot") |
| [A growing archive of gates that can run again](recurrent_program/README.md) | [recurrent_direct.py](recurrent_program/recurrent_direct.py) · [recurrent_program.py](recurrent_program/recurrent_program.py) | [1 of 9](../../Rule30/RecurrentProgram.lean "Rule30.RecurrentProgram") |
| [One bit controls a register 6,331 cells away](recurrent_range/README.md) | [recurrent_range.py](recurrent_range/recurrent_range.py) | [1 of 6](../../Rule30/RecurrentRangeStart.lean "Rule30.RecurrentRangeStart") |
| [A moving register keeps affecting stationary cells](recurrent_station/README.md) | [recurrent_station.py](recurrent_station/recurrent_station.py) | [1 of 4](../../Rule30/RecurrentStationControl.lean "Rule30.RecurrentStationControl") |
| [Running a Boolean program in Rule 30](register/README.md) | [register.py](register/register.py) | [1 of 7](../../Rule30/Register.lean "Rule30.Register") |
| [Parallel receivers for archived writes](reread/README.md) | [recurrent_reread.py](reread/recurrent_reread.py) | [1 of 4](../../Rule30/RecurrentRereadTrace.lean "Rule30.RecurrentRereadTrace") |
| [Both data cells survive to the next read](retained/README.md) | [retained.py](retained/retained.py) | [1 of 9](../../Rule30/RetainDemo.lean "Rule30.RetainDemo") |
| [Repeated round trips and a physical NAND](return_loops/README.md) | [reflect_loop.py](return_loops/reflect_loop.py) | — |
| [Two writes on the same pair of rays](rewritten_tape/README.md) | [rewritten_tape.py](rewritten_tape/rewritten_tape.py) | [Open](../../Rule30/Crossing.lean "Rule30.Crossing") |
| [A bit moving to the right at speed 1/10](right_memory/README.md) | [right_memory.py](right_memory/right_memory.py) | — |
| [Broadcasting a finite word from a translated single cell](ring_choice/README.md) | [ring_choice.py](ring_choice/ring_choice.py) · [ring_choice_store.py](ring_choice/ring_choice_store.py) | [1 of 5](../../Rule30/RingChoiceNibble.lean "Rule30.RingChoiceNibble") |
| [Growing spatial periods and programmable scans](ring_scan/README.md) | [ring_link.py](ring_scan/ring_link.py) · [ring_scan.py](ring_scan/ring_scan.py) | [1 of 2](../../Rule30/Ring.lean "Rule30.Ring") |
| [A written bit chooses a second destination 6,355 ticks later](rotating_loop/README.md) | [rotating_loop.py](rotating_loop/rotating_loop.py) | [1 of 8](../../Rule30/RotatingDriver.lean "Rule30.RotatingDriver") |
| [A rightward bit that turns, returns and rings a stationary alarm](round_trip/README.md) | [round_trip.py](round_trip/round_trip.py) | [1 of 3](../../Rule30/RoundTrip.lean "Rule30.RoundTrip") |
| [A pass through independently loaded pairs](routed_tape/README.md) | [routed_tape.py](routed_tape/routed_tape.py) | [1 of 6](../../Rule30/Crossing/TargetsData.lean "Rule30.Crossing.TargetsData") |
| [One register writes into another](routed_writes/README.md) | [routed_writes.py](routed_writes/routed_writes.py) | [1 of 3](../../Rule30/Crossing/Transfer.lean "Rule30.Crossing.Transfer") |
| [Reversible packet operations](routing/README.md) | [routing.py](routing/routing.py) | — |
| [Three raw inputs for the reversible router](routing_load/README.md) | [routing_load.py](routing_load/routing_load.py) | [Open](../../Rule30/RoutingLoad.lean "Rule30.RoutingLoad") |
| [Finite Rule 30 dynamics and a queue example](rule30/README.md) | [rule30.py](rule30/rule30.py) | — |
| [What a width-based external reader can do with an XOR rule](rule60_control/README.md) | [rule60_control.py](rule60_control/rule60_control.py) | — |
| [A single defect carries through infinitely many register sites](ruler/README.md) | [ruler.py](ruler/ruler.py) | [1 of 3](../../Rule30/Ruler.lean "Rule30.Ruler") |
| [A write returns to a different gate](ruler_return/README.md) | [ruler_return.py](ruler_return/ruler_return.py) | [1 of 2](../../Rule30/RulerLogic.lean "Rule30.RulerLogic") |
| [Two arbitrary Boolean gates at one site](scanner_chain/README.md) | [scanner_chain.py](scanner_chain/scanner_chain.py) | [1 of 2](../../Rule30/CompassCompiler.lean "Rule30.CompassCompiler") |
| [Choose the first twelve scanner outputs](scanner_search/README.md) | [scanner_search.py](scanner_search/scanner_search.py) | [1 of 2](../../Rule30/CompassPrefixes.lean "Rule30.CompassPrefixes") |
| [Synthesizing a code for cyclic tag traces](search/README.md) | [search.py](search/search.py) | — |
| [Computed addressing in 45 cells](selective/README.md) | [selective.py](selective/selective.py) | [1 of 3](../../Rule30/Address.lean "Rule30.Address") |
| [A stationary alarm driven by an evolving right half-row](sensor_orbit/README.md) | [sensor_orbit.py](sensor_orbit/sensor_orbit.py) | [1 of 3](../../Rule30/RawSensor.lean "Rule30.RawSensor") |
| [Programming the rescan controller](sensor_synth/README.md) | [sensor_synth.py](sensor_synth/sensor_synth.py) | [1 of 7](../../Rule30/SensorRescan.lean "Rule30.SensorRescan") |
| [An eight-cell sequencer](sequencer/README.md) | [sequencer.py](sequencer/sequencer.py) | [Open](../../Rule30/Sequencer.lean "Rule30.Sequencer") |
| [Boolean formulas with recurring answers](seven/README.md) | [seven.py](seven/seven.py) | [1 of 7](../../Rule30/RoutingTape.lean "Rule30.RoutingTape") |
| [Testing a five-cell alarm](silence/README.md) | [silence.py](silence/silence.py) | — |
| [How much history must a Rule 110 packet carry?](simulation110_capacity/README.md) | [simulation110_capacity.py](simulation110_capacity/simulation110_capacity.py) | [1 of 3](../../Rule30/Simulation110Capacity.lean "Rule30.Simulation110Capacity") |
| [A nonregular marked tag language with a fixed Rule 30 alarm](sparse_tag/README.md) | [sparse_tag.py](sparse_tag/sparse_tag.py) · [sparse_tag_direct.py](sparse_tag/sparse_tag_direct.py) | [1 of 20](../../Rule30/SparseTagAlarm.lean "Rule30.SparseTagAlarm") |
| [A nonregular tag language with a stationary alarm and a passive frame reader](sparse_tag_frames/README.md) | [sparse_tag_frames.py](sparse_tag_frames/sparse_tag_frames.py) | [1 of 13](../../Rule30/SparseTagConstruction.lean "Rule30.SparseTagConstruction") |
| [Reading the alarm's own inputs](sparse_tag_shared/README.md) | [sparse_tag_shared.py](sparse_tag_shared/sparse_tag_shared.py) | [1 of 8](../../Rule30/SparseTagShared.lean "Rule30.SparseTagShared") |
| [How much data can two clock traces hide?](station_capacity/README.md) | — | [1 of 2](../../Rule30/StationCapacity.lean "Rule30.StationCapacity") |
| [A growing scan and a command read back by a moving register](sweep/README.md) | [sweep.py](sweep/sweep.py) | — |
| [A conditional write that controls the next read](switch_chain/README.md) | [switch_chain.py](switch_chain/switch_chain.py) | [1 of 10](../../Rule30/SwitchChain.lean "Rule30.SwitchChain") |
| [A zero branch at every height](tapped/README.md) | [interleave.py](tapped/interleave.py) · [tapped.py](tapped/tapped.py) | [1 of 8](../../Rule30/Interleave.lean "Rule30.Interleave") |
| [Recurrent selective writes with literal data](tapped_flow/README.md) | [tapped_flow.py](tapped_flow/tapped_flow.py) | [1 of 3](../../Rule30/TappedPrefix.lean "Rule30.TappedPrefix") |
| [A borrow chooses a write, a reread and a later decision](tapped_mux/README.md) | [tapped_chain.py](tapped_mux/tapped_chain.py) · [tapped_mux.py](tapped_mux/tapped_mux.py) · [tapped_select.py](tapped_mux/tapped_select.py) | [1 of 11](../../Rule30/TappedPack.lean "Rule30.TappedPack") |
| [An ordinary write followed by one physical change](tapped_single/README.md) | — | [Open](../../Rule30/TappedSingle.lean "Rule30.TappedSingle") |
| [A computed bit chooses where to write](target_switch/README.md) | [target_switch.py](target_switch/target_switch.py) | [1 of 5](../../Rule30/Crossing/Switch.lean "Rule30.Crossing.Switch") |
| [A recurring NOR on the edge of a growing word](tide/README.md) | [tide.py](tide/tide.py) | [1 of 16](../../Rule30/TideReader.lean "Rule30.TideReader") |
| [A repeatedly writable port at site 33](tide_register/README.md) | [tide_register.py](tide_register/tide_register.py) | [1 of 8](../../Rule30/TideRegisterData.lean "Rule30.TideRegisterData") |
| [Repeating a request over a lossy stationary port](tide_register_loss/README.md) | [tide_register_loss.py](tide_register_loss/tide_register_loss.py) | [1 of 6](../../Rule30/TideRegisterPassive.lean "Rule30.TideRegisterPassive") |
| [A stationary 22-tick clock hears three generated heads](tide_watch/README.md) | [tide_watch.py](tide_watch/tide_watch.py) | [1 of 5](../../Rule30/TideWatchSource.lean "Rule30.TideWatchSource") |
| [Successive clock digits reach two moving wires](trace_shift/README.md) | [trace_shift.py](trace_shift/trace_shift.py) | [1 of 10](../../Rule30/TraceShiftBatch.lean "Rule30.TraceShiftBatch") |
| [From state visits to arbitrary register actions](transitivity/README.md) | [transit.py](transitivity/transit.py) | [1 of 13](../../Rule30/TransitCatalog.lean "Rule30.TransitCatalog") |
| [A moving address writes an option before the read](traveling_dispatch/README.md) | [front_dispatch.py](traveling_dispatch/front_dispatch.py) · [front_dispatch_certificate.py](traveling_dispatch/front_dispatch_certificate.py) | [1 of 6](../../Rule30/DispatchPeriod.lean "Rule30.DispatchPeriod") |
| [A traveling NAND writes into fresh cells](traveling_nand/README.md) | [front.py](traveling_nand/front.py) · [front_certificate.py](traveling_nand/front_certificate.py) | [1 of 13](../../Rule30/FrontAbsolute.lean "Rule30.FrontAbsolute") |
| [A traveling chain of NOR gates](traveling_nor/README.md) | [front_nor.py](traveling_nor/front_nor.py) · [front_nor_certificate.py](traveling_nor/front_nor_certificate.py) | [1 of 5](../../Rule30/PulseComputer.lean "Rule30.PulseComputer") |
| [Two traveling registers](traveling_pair/README.md) | [front_pair.py](traveling_pair/front_pair.py) · [front_pair_certificate.py](traveling_pair/front_pair_certificate.py) | [1 of 3](../../Rule30/PairComputer.lean "Rule30.PairComputer") |
| [A moving trit starts a stationary alarm](trit_latch/README.md) | [trit_latch.py](trit_latch/trit_latch.py) | [1 of 10](../../Rule30/TritProgram.lean "Rule30.TritProgram") |
| [Two decrements on the same digits](twice/README.md) | [twice.py](twice/twice.py) | [1 of 6](../../Rule30/TwiceCore.lean "Rule30.TwiceCore") |
| [Three writes to one comparison address](twin/README.md) | [twin.py](twin/twin.py) | [Open](../../Rule30/Twin.lean "Rule30.Twin") |
| [A physical NAND result feeds the next gate](twin_nand/README.md) | [recurrent_twin.py](twin_nand/recurrent_twin.py) | [Open](../../Rule30/RecurrentTwinCausal.lean "Rule30.RecurrentTwinCausal") |
| [One gate writes the next command](twin_relay/README.md) | [twin_relay.py](twin_relay/twin_relay.py) | [Open](../../Rule30/TwinRelay.lean "Rule30.TwinRelay") |
| [Five hidden bits in a Rule 30 packet reader](wake/README.md) | [wake.py](wake/wake.py) | [1 of 3](../../Rule30/Wake.lean "Rule30.Wake") |
| [A growing word with a continuously enabled stop test](watched/README.md) | [watched.py](watched/watched.py) | [1 of 12](../../Rule30/WatchedTable.lean "Rule30.WatchedTable") |
| [A computed result reaches unboundedly many new addresses](wave_archive/README.md) | [wave_archive.py](wave_archive/wave_archive.py) | — |
| [A stored selector chooses the time of the next write](wave_tape/README.md) | [wave_tape.py](wave_tape/wave_tape.py) | [Open](../../Rule30/Crossing.lean "Rule30.Crossing") |
| [Counting by changing the time an instruction takes](weighted/README.md) | [weighted.py](weighted/weighted.py) | [1 of 5](../../Rule30/Weighted.lean "Rule30.Weighted") |
| [A scheduled zero test with a usable result](zero/README.md) | [zero_test.py](zero/zero_test.py) | [1 of 5](../../Rule30/Square.lean "Rule30.Square") |
