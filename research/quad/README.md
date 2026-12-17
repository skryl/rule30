# Paired writes and computed memory addresses

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [A growing archive of paired writes](amp/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find QUAD_AMP
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [A growing archive of paired writes](amp/README.md) | [quad_amp.py](amp/quad_amp.py) | [Open](../../Rule30/Quad/AmpMemory.lean "Rule30.Quad.AmpMemory") |
| [A zero test that addresses the next memory operation](branch/README.md) | [quad_branch.py](branch/quad_branch.py) | [1 of 6](../../Rule30/Quad/GliderBranchSeed.lean "Rule30.Quad.GliderBranchSeed") |
| [One detector result reaches the next controller](carry/README.md) | [quad_carry.py](carry/quad_carry.py) | [Open](../../Rule30/Quad/CarryRoute.lean "Rule30.Quad.CarryRoute") |
| [A selected write chooses the next address and delay](choice/README.md) | [quad_choice.py](choice/quad_choice.py) | [1 of 8](../../Rule30/Quad/GliderChoiceDrift.lean "Rule30.Quad.GliderChoiceDrift") |
| [Cyclic Boolean programs on a growing Rule 30 register](command/README.md) | [quad_command.py](command/quad_command.py) | [1 of 4](../../Rule30/Quad/CommandLagTrace.lean "Rule30.Quad.CommandLagTrace") |
| [Two stored bits drive five gates on one Rule 30 orbit](command_pair/README.md) | [quad_command_pair.py](command_pair/quad_command_pair.py) | [Open](../../Rule30/Quad/CommandPairCause.lean "Rule30.Quad.CommandPairCause") |
| [A stored answer determines a later data enable](command_recall/README.md) | [quad_command_recall.py](command_recall/quad_command_recall.py) | [Open](../../Rule30/Quad/CommandRecallAlarm.lean "Rule30.Quad.CommandRecallAlarm") |
| [One stored bit changes four later gates](command_relay/README.md) | [quad_command_relay.py](command_relay/quad_command_relay.py) | [Open](../../Rule30/Quad/CommandRelayRepeat.lean "Rule30.Quad.CommandRelayRepeat") |
| [A moving accumulator uses each write in the next instruction](courier/README.md) | [quad_courier.py](courier/quad_courier.py) | [1 of 7](../../Rule30/Quad/GliderCourier.lean "Rule30.Quad.GliderCourier") |
| [A count controls recurring access to memory](delay/README.md) | [quad_delay.py](delay/quad_delay.py) | [1 of 11](../../Rule30/Quad/GliderDelay.lean "Rule30.Quad.GliderDelay") |
| [Two writes and a programmable command](duplex/README.md) | [quad_duplex.py](duplex/quad_duplex.py) | [1 of 2](../../Rule30/Quad/DuplexCode.lean "Rule30.Quad.DuplexCode") |
| [A physical return at a rational multiple of an address](echo/README.md) | [quad_echo.py](echo/quad_echo.py) | [1 of 5](../../Rule30/Quad/GliderEchoCausal.lean "Rule30.Quad.GliderEchoCausal") |
| [A signed result selects a four-bit record at a fixed readout](fetch/README.md) | [quad_fetch.py](fetch/quad_fetch.py) | [1 of 8](../../Rule30/Quad/GliderFetchSensor.lean "Rule30.Quad.GliderFetchSensor") |
| [A 368-tick selector with a growing register](funnel/README.md) | [quad_funnel.py](funnel/quad_funnel.py) | [1 of 13](../../Rule30/CompassArchive.lean "Rule30.CompassArchive") |
| [A computed pulse passes through arbitrarily many records](glider/README.md) | [quad_glider.py](glider/quad_glider.py) | [1 of 7](../../Rule30/Quad/GliderRun.lean "Rule30.Quad.GliderRun") |
| [A nonregular alarm on one fixed moving line](guard/README.md) | [quad_guard.py](guard/quad_guard.py) | [1 of 8](../../Rule30/Quad/GliderGuardWord.lean "Rule30.Quad.GliderGuardWord") |
| [Releasing one bit from a bank of recurring records](hidden/README.md) | [quad_hidden.py](hidden/quad_hidden.py) | [1 of 9](../../Rule30/WatchHeadClock.lean "Rule30.WatchHeadClock") |
| [A stationary one-cell alarm for arithmetic programs](lamp/README.md) | [quad_lamp.py](lamp/quad_lamp.py) | [1 of 9](../../Rule30/ReturnMemory.lean "Rule30.ReturnMemory") |
| [A parity recurrence with a fixed Rule 30 detector](parity/README.md) | [quad_parity.py](parity/quad_parity.py) | [Open](../../Rule30/Quad/ParityMediate.lean "Rule30.Quad.ParityMediate") |
| [Reading a signed address and a NOR result](pulse/README.md) | [quad_pulse.py](pulse/quad_pulse.py) | — |
| [Routes from arbitrarily distant records to the fixed detector](reach/README.md) | [quad_reach.py](reach/quad_reach.py) | [Open](../../Rule30/Quad/Reach.lean "Rule30.Quad.Reach") |
| [Two stored bits return to the 272-tick station](remote/README.md) | [quad_remote.py](remote/quad_remote.py) | [1 of 2](../../Rule30/Quad/RemoteFar.lean "Rule30.Quad.RemoteFar") |
| [Remote writes can select the next word test](rhythm/README.md) | [quad_rhythm.py](rhythm/quad_rhythm.py) | [1 of 8](../../Rule30/Quad/GliderRhythmRun.lean "Rule30.Quad.GliderRhythmRun") |
| [Transfers at increasing Rule 30 addresses](rising/README.md) | — | [1 of 2](../../Rule30/Quad/RisingSchedule.lean "Rule30.Quad.RisingSchedule") |
| [A stored decision selects the first writable transfer](shuttle/README.md) | [quad_shuttle.py](shuttle/quad_shuttle.py) | [1 of 2](../../Rule30/Quad/ShuttleWatch.lean "Rule30.Quad.ShuttleWatch") |
| [Two shuttle branches return to the same gate](shuttle_join/README.md) | [quad_shuttle_join.py](shuttle_join/quad_shuttle_join.py) | [1 of 3](../../Rule30/Quad/ShuttleCommon.lean "Rule30.Quad.ShuttleCommon") |
| [A stationary Rule 30 gate reads a fresh site](station/README.md) | [quad_station.py](station/quad_station.py) | [1 of 9](../../Rule30/Quad/Machine.lean "Rule30.Quad.Machine") |
| [Repeating selection from pairs of physical cells](table/README.md) | [quad_table.py](table/quad_table.py) | [Open](../../Rule30/Quad/GliderTableRun.lean "Rule30.Quad.GliderTableRun") |
| [A signed timing counter and a recurring two-cell zero test](tally/README.md) | [quad_tally.py](tally/quad_tally.py) | [1 of 8](../../Rule30/Quad/GliderTallyReply.lean "Rule30.Quad.GliderTallyReply") |
| [A signed sum sets the first alarm time at one fixed site](threshold/README.md) | [quad_threshold.py](threshold/quad_threshold.py) | [1 of 13](../../Rule30/Quad/GliderThresholdRace.lean "Rule30.Quad.GliderThresholdRace") |
| [An updated command controls a write in the next record](transfer/README.md) | [quad_transfer.py](transfer/quad_transfer.py) | [1 of 5](../../Rule30/Quad/GliderStage.lean "Rule30.Quad.GliderStage") |
| [A written selector chooses a carry location and a memory clock](wave/README.md) | [quad_wave.py](wave/quad_wave.py) | [1 of 7](../../Rule30/Quad/WaveMachine.lean "Rule30.Quad.WaveMachine") |
