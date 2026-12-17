# Spatial counters and conditional writes

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Two spatial counters and a live zero-controlled write](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find DOUBLE_TAPE
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [A stationary alarm for an arbitrary guarded signal](alarm/README.md) | [double_tape_alarm.py](alarm/double_tape_alarm.py) | [1 of 7](../../Rule30/DoubleTapeCascadeMount.lean "Rule30.DoubleTapeCascadeMount") |
| [A stationary all-tick receiver for the returning carry](beacon/README.md) | [double_tape_beacon.py](beacon/double_tape_beacon.py) | [Open](../../Rule30/DoubleTapeBeaconCounter.lean "Rule30.DoubleTapeBeaconCounter") |
| [An autonomous decrement, a zero test and a downstream write](branch/README.md) | [double_tape_branch.py](branch/double_tape_branch.py) | [1 of 8](../../Rule30/DoubleTapeBranchFixed.lean "Rule30.DoubleTapeBranchFixed") |
| [Geometric zero launches a signed byte update](byte/README.md) | [double_tape_byte.py](byte/double_tape_byte.py) | [1 of 5](../../Rule30/DoubleTapeBytePair.lean "Rule30.DoubleTapeBytePair") |
| [An arbitrary-width borrow chain driven by a geometric zero](cascade/README.md) | [double_tape_cascade.py](cascade/double_tape_cascade.py) | [1 of 9](../../Rule30/DoubleTapeCascadePair.lean "Rule30.DoubleTapeCascadePair") |
| [A recurring controlled write to a free target](control/README.md) | [double_tape_control.py](control/double_tape_control.py) | [1 of 3](../../Rule30/DoubleTapeSeparation.lean "Rule30.DoubleTapeSeparation") |
| [Changing memory below recurring commands](cycles/README.md) | [double_tape_cycles.py](cycles/double_tape_cycles.py) | [1 of 4](../../Rule30/DoubleTapeCycles.lean "Rule30.DoubleTapeCycles") |
| [A selectable up/down counter with a persistent zero write](direction/README.md) | [double_tape_direction.py](direction/double_tape_direction.py) | [1 of 4](../../Rule30/DoubleTapeDigits.lean "Rule30.DoubleTapeDigits") |
| [From a two-counter reply to recurring physical writes](dispatch/README.md) | [double_tape_dispatch.py](dispatch/double_tape_dispatch.py) | [Open](../../Rule30/DoubleTapeDispatchCounter.lean "Rule30.DoubleTapeDispatchCounter") |
| [A carry can operate the next guarded digit](dispatch_loop/README.md) | [double_tape_dispatch_loop.py](dispatch_loop/double_tape_dispatch_loop.py) | [Open](../../Rule30/DoubleTapeDispatchLoop.lean "Rule30.DoubleTapeDispatchLoop") |
| [A two-counter reply that returns to the same cell](dispatch_ring/README.md) | [double_tape_dispatch_ring.py](dispatch_ring/double_tape_dispatch_ring.py) | [Open](../../Rule30/DoubleTapeDispatchRing.lean "Rule30.DoubleTapeDispatchRing") |
| [A geometric zero detector writes three bits](gapped/README.md) | [double_tape_gapped.py](gapped/double_tape_gapped.py) | [1 of 7](../../Rule30/DoubleTapeGappedPair.lean "Rule30.DoubleTapeGappedPair") |
| [Two geometric counters with a signed zero branch](geometric/README.md) | [double_tape_geometric.py](geometric/double_tape_geometric.py) | [1 of 5](../../Rule30/DoubleTapeGeometricPair.lean "Rule30.DoubleTapeGeometricPair") |
| [A borrow can continue beyond every finite observation depth](infinite/README.md) | [double_tape_infinite.py](infinite/double_tape_infinite.py) | [1 of 4](../../Rule30/DoubleTapeCascadeInfinite.lean "Rule30.DoubleTapeCascadeInfinite") |
| [Two spatial counters and a live zero-controlled write](overview/README.md) | [double_tape.py](overview/double_tape.py) | [1 of 4](../../Rule30/DoubleTape.lean "Rule30.DoubleTape") |
| [A geometric marker drives an infinite borrow chain](panel/README.md) | [double_tape_panel.py](panel/double_tape_panel.py) | [1 of 3](../../Rule30/DoubleTapeCascadePanel.lean "Rule30.DoubleTapeCascadePanel") |
| [A recurring branch on live eastern cells](probe/README.md) | [double_tape_probe.py](probe/double_tape_probe.py) | [Open](../../Rule30/DoubleTapeProbeRelay.lean "Rule30.DoubleTapeProbeRelay") |
| [One moving program for every geometric decrement](probe_autonomous/README.md) | [double_tape_probe_autonomous.py](probe_autonomous/double_tape_probe_autonomous.py) | [Open](../../Rule30/DoubleTapeProbeAutonomous.lean "Rule30.DoubleTapeProbeAutonomous") |
| [One moving bit reader at physical speed](probe_beam/README.md) | [double_tape_probe_beam.py](probe_beam/double_tape_probe_beam.py) | [Open](../../Rule30/DoubleTapeProbeBeamCost.lean "Rule30.DoubleTapeProbeBeamCost") |
| [A growing binary counter on the marked orbit](probe_counter/README.md) | [double_tape_probe_counter.py](probe_counter/double_tape_probe_counter.py) | [Open](../../Rule30/DoubleTapeProbePath.lean "Rule30.DoubleTapeProbePath") |
| [An unbounded geometric input to the live probe](probe_distance/README.md) | [double_tape_probe_distance.py](probe_distance/double_tape_probe_distance.py) | [Open](../../Rule30/DoubleTapeProbeDistanceAlarm.lean "Rule30.DoubleTapeProbeDistanceAlarm") |
| [A one-cell direction pin and recurring signed arithmetic](probe_drive/README.md) | [double_tape_probe_drive.py](probe_drive/double_tape_probe_drive.py) | [Open](../../Rule30/DoubleTapeProbeDriveStart.lean "Rule30.DoubleTapeProbeDriveStart") |
| [Two externally clocked counters in one Rule 30 row](probe_duo/README.md) | [double_tape_probe_duo.py](probe_duo/double_tape_probe_duo.py) | [Open](../../Rule30/DoubleTapeProbeDuoPassRun.lean "Rule30.DoubleTapeProbeDuoPassRun") |
| [Raw carry gates on the marked counter](probe_logic/README.md) | [double_tape_probe_logic.py](probe_logic/double_tape_probe_logic.py) | [Open](../../Rule30/DoubleTapeProbeLogicContact.lean "Rule30.DoubleTapeProbeLogicContact") |
| [Live samples drive paired subtractions](probe_machine/README.md) | [double_tape_probe_machine.py](probe_machine/double_tape_probe_machine.py) | [Open](../../Rule30/DoubleTapeProbeMachine.lean "Rule30.DoubleTapeProbeMachine") |
| [An externally clocked counter that can change direction](probe_mirror/README.md) | [double_tape_probe_mirror.py](probe_mirror/double_tape_probe_mirror.py) | [Open](../../Rule30/DoubleTapeProbeMirrorBudget.lean "Rule30.DoubleTapeProbeMirrorBudget") |
| [A stationary detector sharing the retained carry](probe_observed/README.md) | [double_tape_probe_observed.py](probe_observed/double_tape_probe_observed.py) | [Open](../../Rule30/DoubleTapeProbeObserved.lean "Rule30.DoubleTapeProbeObserved") |
| [One periodic supply and an unbounded live carry test](probe_supply/README.md) | [double_tape_probe_supply.py](probe_supply/double_tape_probe_supply.py) | [Open](../../Rule30/DoubleTapeProbeSupplyClock.lean "Rule30.DoubleTapeProbeSupplyClock") |
| [Two counters observed one bit at a time](probe_sweep/README.md) | [double_tape_probe_sweep.py](probe_sweep/double_tape_probe_sweep.py) | [Open](../../Rule30/DoubleTapeProbeSweepReader.lean "Rule30.DoubleTapeProbeSweepReader") |
| [Two geometric counters and a live transfer](probe_twin/README.md) | [double_tape_probe_twin.py](probe_twin/double_tape_probe_twin.py) | [Open](../../Rule30/DoubleTapeProbeTwinLimits.lean "Rule30.DoubleTapeProbeTwinLimits") |
| [A retained physical digit and its live carry](probe_wheel/README.md) | [double_tape_probe_wheel.py](probe_wheel/double_tape_probe_wheel.py) | [Open](../../Rule30/DoubleTapeProbeControl.lean "Rule30.DoubleTapeProbeControl") |
| [Four stationary states through a five-state device](quad/README.md) | [double_tape_quad.py](quad/double_tape_quad.py) | [Open](../../Rule30/DoubleTapeQuad.lean "Rule30.DoubleTapeQuad") |
| [Three successive debits on one literal](quad_arithmetic/README.md) | [double_tape_quad_arithmetic.py](quad_arithmetic/double_tape_quad_arithmetic.py) | [Open](../../Rule30/DoubleTapeQuadCode.lean "Rule30.DoubleTapeQuadCode") |
| [Stationary readings inside unmodified four-state arithmetic](quad_flash/README.md) | [double_tape_quad_flash.py](quad_flash/double_tape_quad_flash.py) | [Open](../../Rule30/DoubleTapeQuadFlashEdit.lean "Rule30.DoubleTapeQuadFlashEdit") |
| [A recurring stationary alarm during two-bank arithmetic](quad_gate/README.md) | [double_tape_quad_gate.py](quad_gate/double_tape_quad_gate.py) | [Open](../../Rule30/DoubleTapeQuadGateEdit.lean "Rule30.DoubleTapeQuadGateEdit") |
| [A fixed terminal detector for four live states](quad_report/README.md) | [double_tape_quad_report.py](quad_report/double_tape_quad_report.py) | [1 of 8](../../Rule30/DoubleTapeSeal.lean "Rule30.DoubleTapeSeal") |
| [Repeated marked four-state transitions at one stationary pattern](quad_watch/README.md) | [double_tape_quad_watch.py](quad_watch/double_tape_quad_watch.py) | [1 of 4](../../Rule30/DoubleTapeQuadWatchPeriod.lean "Rule30.DoubleTapeQuadWatchPeriod") |
| [A synchronized write below the branch target](reach/README.md) | [double_tape_reach.py](reach/double_tape_reach.py) | [Open](../../Rule30/DoubleTapeReach.lean "Rule30.DoubleTapeReach") |
| [A stationary detector that waits indefinitely](receiver/README.md) | [double_tape_receiver.py](receiver/double_tape_receiver.py) | [1 of 6](../../Rule30/DoubleTapeReceiverMonitor.lean "Rule30.DoubleTapeReceiverMonitor") |
| [A fixed 64-cell detector for arbitrary finite rewrites](remote/README.md) | [double_tape_remote.py](remote/double_tape_remote.py) | [1 of 8](../../Rule30/DoubleTapeRemotePath.lean "Rule30.DoubleTapeRemotePath") |
| [Two independent words, one live sum ray](remote_adder/README.md) | [double_tape_remote_adder.py](remote_adder/double_tape_remote_adder.py) | [1 of 8](../../Rule30/DoubleTapeRemoteAlarm.lean "Rule30.DoubleTapeRemoteAlarm") |
| [Five sites or six ticks for a finite rewrite train](remote_beat/README.md) | [double_tape_remote_beat.py](remote_beat/double_tape_remote_beat.py) | [1 of 9](../../Rule30/DoubleTapeRemoteBeatReport.lean "Rule30.DoubleTapeRemoteBeatReport") |
| [Automatic return of both command regions](repeat/README.md) | — | [Open](../../Rule30/DoubleTapeRepeat.lean "Rule30.DoubleTapeRepeat") |
| [A stationary multiplexer with recurring physical feedback](rhythm/README.md) | [double_tape_rhythm.py](rhythm/double_tape_rhythm.py) | [1 of 8](../../Rule30/DoubleTapeRhythmCounter.lean "Rule30.DoubleTapeRhythmCounter") |
| [Repeated sampling of a live exterior in Rule 30](sensor/README.md) | [double_tape_sensor.py](sensor/double_tape_sensor.py) | [Open](../../Rule30/DoubleTapeSensorCounter.lean "Rule30.DoubleTapeSensorCounter") |
| [A moving counter bit directly controls two Rule 30 gates](socket/README.md) | [double_tape_socket.py](socket/double_tape_socket.py) | [1 of 5](../../Rule30/DoubleTapeSocket.lean "Rule30.DoubleTapeSocket") |
| [A signed unit transfer into a counter of arbitrary width](socket_add/README.md) | [double_tape_socket_add.py](socket_add/double_tape_socket_add.py) | [1 of 6](../../Rule30/DoubleTapeSocketAdd.lean "Rule30.DoubleTapeSocketAdd") |
| [A recurring stationary branch detector](station/README.md) | [double_tape_station.py](station/double_tape_station.py) | [Open](../../Rule30/DoubleTapeStationTap.lean "Rule30.DoubleTapeStationTap") |
| [Two stock edits and a westbound response](stride/README.md) | [double_tape_stride.py](stride/double_tape_stride.py) | [1 of 8](../../Rule30/DoubleTapeStridePair.lean "Rule30.DoubleTapeStridePair") |
| [One counter controls a write on the other](switch/README.md) | [double_tape_switch.py](switch/double_tape_switch.py) | [Open](../../Rule30/DoubleTapeSwitch.lean "Rule30.DoubleTapeSwitch") |
| [A stationary trit with a physical conditional branch](three/README.md) | [double_tape_three.py](three/double_tape_three.py) | [Open](../../Rule30/DoubleTapeThreePatch.lean "Rule30.DoubleTapeThreePatch") |
| [Subtracting while retaining two program labels](three_borrow/README.md) | [double_tape_three_borrow.py](three_borrow/double_tape_three_borrow.py) | [Open](../../Rule30/DoubleTapeThreeBorrowPair.lean "Rule30.DoubleTapeThreeBorrowPair") |
| [A stationary trit with a physical arithmetic return](three_cycle/README.md) | [double_tape_three_cycle.py](three_cycle/double_tape_three_cycle.py) | [Open](../../Rule30/DoubleTapeThreeOrbit.lean "Rule30.DoubleTapeThreeOrbit") |
| [Finite stationary trit programs with permanent shutdown](three_end/README.md) | [double_tape_three_end.py](three_end/double_tape_three_end.py) | [1 of 4](../../Rule30/DoubleTapeThreeEnd.lean "Rule30.DoubleTapeThreeEnd") |
| [A live label selects the order of two counter instructions](three_pair/README.md) | [double_tape_three_pair.py](three_pair/double_tape_three_pair.py) | [1 of 5](../../Rule30/DoubleTapeThreePairSim.lean "Rule30.DoubleTapeThreePairSim") |
| [Choosing the arithmetic bank with a physical program label](three_pick/README.md) | [double_tape_three_pick.py](three_pick/double_tape_three_pick.py) | [Open](../../Rule30/DoubleTapeThreePickPair.lean "Rule30.DoubleTapeThreePickPair") |
| [Reporting only at selected stationary returns](three_report/README.md) | [double_tape_three_report.py](three_report/double_tape_three_report.py) | [1 of 3](../../Rule30/DoubleTapeThreeReportRun.lean "Rule30.DoubleTapeThreeReportRun") |
| [Two-counter machines with recurring register operations](three_schedule/README.md) | [double_tape_three_schedule.py](three_schedule/double_tape_three_schedule.py) | [1 of 4](../../Rule30/TwoMachine.lean "Rule30.TwoMachine") |
| [Two independent tests in 4,444 ticks](three_short/README.md) | [double_tape_three_short.py](three_short/double_tape_three_short.py) | [1 of 9](../../Rule30/DoubleTapeThreeShortPhysical.lean "Rule30.DoubleTapeThreeShortPhysical") |
| [Detecting arithmetic returns at every tick](three_signal/README.md) | [double_tape_three_signal.py](three_signal/double_tape_three_signal.py) | [Open](../../Rule30/DoubleTapeThreeSignal.lean "Rule30.DoubleTapeThreeSignal") |
| [All-tick detection for the stationary trit](three_sync/README.md) | [double_tape_three_sync.py](three_sync/double_tape_three_sync.py) | [Open](../../Rule30/DoubleTapeThreeSync.lean "Rule30.DoubleTapeThreeSync") |
| [The next debit consumes the actual written word](three_tandem/README.md) | [double_tape_three_tandem.py](three_tandem/double_tape_three_tandem.py) | [Open](../../Rule30/DoubleTapeThreeTandemFinite.lean "Rule30.DoubleTapeThreeTandemFinite") |
| [A computed X branch writes a second register](three_transfer/README.md) | [double_tape_three_transfer.py](three_transfer/double_tape_three_transfer.py) | [Open](../../Rule30/DoubleTapeThreeTandemSim.lean "Rule30.DoubleTapeThreeTandemSim") |
| [A live arithmetic branch into the stationary trit](trit/README.md) | [double_tape_trit.py](trit/double_tape_trit.py) | [Open](../../Rule30/DoubleTapeTritCounter.lean "Rule30.DoubleTapeTritCounter") |
| [A joint-zero answer writes infinitely many rays](wave/README.md) | [double_tape_wave.py](wave/double_tape_wave.py) | [Open](../../Rule30/DoubleTapeWaveInput.lean "Rule30.DoubleTapeWaveInput") |
