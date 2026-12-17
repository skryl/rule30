# Remote inputs to programmable Boolean gates

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [An independent eastern bit reaches the moving pin](east/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find DRUM_EAST
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [An independent eastern bit reaches the moving pin](east/README.md) | [drum_east.py](east/drum_east.py) | [1 of 3](../../Rule30/DrumEastTable.lean "Rule30.DrumEastTable") |
| [A remote input reaches a register](east_connect/README.md) | [drum_east_connect.py](east_connect/drum_east_connect.py) | [1 of 5](../../Rule30/DrumEastStore.lean "Rule30.DrumEastStore") |
| [Two remote inputs reach successive registers](east_dual/README.md) | [drum_east_dual.py](east_dual/drum_east_dual.py) | [1 of 6](../../Rule30/DrumEastDualLoad.lean "Rule30.DrumEastDualLoad") |
| [Two independent bits return in order](east_fifo/README.md) | [drum_east_fifo.py](east_fifo/drum_east_fifo.py) | [1 of 5](../../Rule30/DrumEastFifoStore.lean "Rule30.DrumEastFifoStore") |
| [A physical signal returns after two slots](east_lamp/README.md) | [drum_east_lamp.py](east_lamp/drum_east_lamp.py) | [1 of 9](../../Rule30/DrumEastLampCore.lean "Rule30.DrumEastLampCore") |
| [Read every computed write from one row](east_lamp_archive/README.md) | [drum_east_lamp_archive.py](east_lamp_archive/drum_east_lamp_archive.py) | [1 of 2](../../Rule30/DrumEastLampStreamArchive.lean "Rule30.DrumEastLampStreamArchive") |
| [Two fixed input sites for every four-state update](east_lamp_double/README.md) | [drum_east_lamp_double.py](east_lamp_double/drum_east_lamp_double.py) | [1 of 8](../../Rule30/DrumEastLampDouble.lean "Rule30.DrumEastLampDouble") |
| [One moving test for any four-state acceptance table](east_lamp_filter/README.md) | [drum_east_lamp_filter.py](east_lamp_filter/drum_east_lamp_filter.py) | [1 of 5](../../Rule30/DrumEastLampFilter.lean "Rule30.DrumEastLampFilter") |
| [A computed write in a two-slot cycle](east_lamp_gate/README.md) | — | [1 of 4](../../Rule30/DrumEastLampGateCheck.lean "Rule30.DrumEastLampGateCheck") |
| [Active writes for all 256 three-input functions](east_lamp_logic/README.md) | [drum_east_lamp_logic.py](east_lamp_logic/drum_east_lamp_logic.py) | [1 of 2](../../Rule30/DrumEastLampStreamLogic.lean "Rule30.DrumEastLampStreamLogic") |
| [A Mealy output and the next state on one path](east_lamp_mealy/README.md) | [drum_east_lamp_mealy.py](east_lamp_mealy/drum_east_lamp_mealy.py) | [1 of 5](../../Rule30/DrumEastLampMealy.lean "Rule30.DrumEastLampMealy") |
| [Read each new answer along one slow path](east_lamp_reader/README.md) | [drum_east_lamp_reader.py](east_lamp_reader/drum_east_lamp_reader.py) | [1 of 7](../../Rule30/DrumEastLampReader.lean "Rule30.DrumEastLampReader") |
| [Eleven slots for any input-selected four-state transition](east_lamp_short/README.md) | [drum_east_lamp_short.py](east_lamp_short/drum_east_lamp_short.py) | [1 of 6](../../Rule30/DrumEastLampShort.lean "Rule30.DrumEastLampShort") |
| [Independent input pins enter the moving queue](east_lamp_stream/README.md) | — | [1 of 8](../../Rule30/DrumEastLampBound.lean "Rule30.DrumEastLampBound") |
| [A three-bit register with a conditional write](east_lamp_three/README.md) | [drum_east_lamp_three.py](east_lamp_three/drum_east_lamp_three.py) | [1 of 5](../../Rule30/DrumEastLampThreeCheck.lean "Rule30.DrumEastLampThreeCheck") |
| [Four-state input transducers on a single Rule 30 path](east_lamp_transducer/README.md) | [drum_east_lamp_transducer.py](east_lamp_transducer/drum_east_lamp_transducer.py) | [1 of 10](../../Rule30/DrumEastLampBranchMachine.lean "Rule30.DrumEastLampBranchMachine") |
| [Two circulating physical bits with a one-cell overwrite](east_roll/README.md) | [drum_east_roll.py](east_roll/drum_east_roll.py) | [1 of 5](../../Rule30/DrumEastRollRide.lean "Rule30.DrumEastRollRide") |
| [A recurring return with an arbitrarily long delay](latch/README.md) | [drum_latch.py](latch/drum_latch.py) | [1 of 9](../../Rule30/DrumLatchTable.lean "Rule30.DrumLatchTable") |
| [Three individual writes return as three one-cell reads](mirror/README.md) | [drum_mirror.py](mirror/drum_mirror.py) | [1 of 2](../../Rule30/DrumMirror.lean "Rule30.DrumMirror") |
| [An active three-way return on one Rule 30 orbit](mirror_active/README.md) | [drum_mirror_active.py](mirror_active/drum_mirror_active.py) | [1 of 5](../../Rule30/PentaTernIsolation.lean "Rule30.PentaTernIsolation") |
| [One setup for infinitely many signal bursts](mirror_infinite/README.md) | — | [1 of 2](../../Rule30/DrumMirrorInfinite.lean "Rule30.DrumMirrorInfinite") |
| [Repeated signals with arbitrarily late delivery](mirror_pump/README.md) | [drum_mirror_pump.py](mirror_pump/drum_mirror_pump.py) | [1 of 5](../../Rule30/DrumMirrorRail.lean "Rule30.DrumMirrorRail") |
| [A returning signal resets the receiver](mirror_stream/README.md) | [drum_mirror_stream.py](mirror_stream/drum_mirror_stream.py) | [1 of 6](../../Rule30/DrumMirrorSeal.lean "Rule30.DrumMirrorSeal") |
| [A physical output bit drives the next operation](pitch/README.md) | [drum_pitch.py](pitch/drum_pitch.py) | [1 of 4](../../Rule30/DrumPitch.lean "Rule30.DrumPitch") |
| [An active carry with one-slot feedback](pitch_carry/README.md) | [drum_pitch_carry.py](pitch_carry/drum_pitch_carry.py) | [1 of 10](../../Rule30/DrumPitchCarryCode.lean "Rule30.DrumPitchCarryCode") |
| [Two overlapping transmissions from a register](pitch_duplex/README.md) | [drum_pitch_duplex.py](pitch_duplex/drum_pitch_duplex.py) | [1 of 6](../../Rule30/DrumPitchDuplex.lean "Rule30.DrumPitchDuplex") |
| [A programmable two-bit write on a periodic clock](pitch_logic/README.md) | [drum_pitch_logic.py](pitch_logic/drum_pitch_logic.py) | [1 of 6](../../Rule30/DrumPitchLogicTable.lean "Rule30.DrumPitchLogicTable") |
| [Two eastern cells drive a programmable receipt](pitch_logic_east/README.md) | [drum_pitch_logic_east.py](pitch_logic_east/drum_pitch_logic_east.py) · [drum_pitch_logic_east_nine.py](pitch_logic_east/drum_pitch_logic_east_nine.py) | [1 of 4](../../Rule30/DrumPitchLogicEastPath.lean "Rule30.DrumPitchLogicEastPath") |
| [Two independent inputs cross successive cards](pitch_logic_intake/README.md) | [drum_pitch_logic_intake.py](pitch_logic_intake/drum_pitch_logic_intake.py) | [1 of 7](../../Rule30/DrumPitchLogicIntake.lean "Rule30.DrumPitchLogicIntake") |
| [A three-site full adder with register writeback](pitch_logic_intake_adder/README.md) | [drum_pitch_logic_intake_adder.py](pitch_logic_intake_adder/drum_pitch_logic_intake_adder.py) | [1 of 3](../../Rule30/DrumPitchLogicIntakeFold.lean "Rule30.DrumPitchLogicIntakeFold") |
| [Programmable writeback through a physical data lamp](pitch_logic_intake_alu/README.md) | [drum_pitch_logic_intake_alu.py](pitch_logic_intake_alu/drum_pitch_logic_intake_alu.py) | [1 of 5](../../Rule30/DrumPitchLogicIntakeALU.lean "Rule30.DrumPitchLogicIntakeALU") |
| [A fixed spatial word reports a three-input gate](pitch_logic_intake_beacon/README.md) | [drum_pitch_logic_intake_beacon.py](pitch_logic_intake_beacon/drum_pitch_logic_intake_beacon.py) | [1 of 5](../../Rule30/DrumPitchLogicIntakeBeacon.lean "Rule30.DrumPitchLogicIntakeBeacon") |
| [A physical affine return on the nine-way clock](pitch_logic_intake_delay/README.md) | [drum_pitch_logic_intake_delay.py](pitch_logic_intake_delay/drum_pitch_logic_intake_delay.py) | [1 of 6](../../Rule30/DrumPitchLogicIntakeDelay.lean "Rule30.DrumPitchLogicIntakeDelay") |
| [Three ternary trees carry two independent input bits and their parity](pitch_logic_intake_forest/README.md) | [drum_pitch_logic_intake_forest.py](pitch_logic_intake_forest/drum_pitch_logic_intake_forest.py) | [1 of 6](../../Rule30/DrumPitchLogicIntakeForest.lean "Rule30.DrumPitchLogicIntakeForest") |
| [The phase selects a physical affine return path](pitch_logic_intake_fork/README.md) | [drum_pitch_logic_intake_fork.py](pitch_logic_intake_fork/drum_pitch_logic_intake_fork.py) | [1 of 8](../../Rule30/DrumPitchLogicIntakeFork.lean "Rule30.DrumPitchLogicIntakeFork") |
| [Two independent bits on three interleaved return paths](pitch_logic_intake_relay/README.md) | [drum_pitch_logic_intake_relay.py](pitch_logic_intake_relay/drum_pitch_logic_intake_relay.py) | [1 of 6](../../Rule30/DrumPitchLogicIntakeRelay.lean "Rule30.DrumPitchLogicIntakeRelay") |
| [A recurring data lamp with a one-site return](pitch_logic_intake_return/README.md) | [drum_pitch_logic_intake_return.py](pitch_logic_intake_return/drum_pitch_logic_intake_return.py) | [1 of 5](../../Rule30/DrumPitchLogicIntakeStage.lean "Rule30.DrumPitchLogicIntakeStage") |
| [Programmable three-input writeback](pitch_logic_intake_ternary/README.md) | [drum_pitch_logic_intake_ternary.py](pitch_logic_intake_ternary/drum_pitch_logic_intake_ternary.py) | [1 of 4](../../Rule30/DrumPitchLogicIntakeSplit.lean "Rule30.DrumPitchLogicIntakeSplit") |
| [A computed bit reaches a ternary tree of receivers](pitch_logic_intake_tree/README.md) | [drum_pitch_logic_intake_tree.py](pitch_logic_intake_tree/drum_pitch_logic_intake_tree.py) | [1 of 7](../../Rule30/DrumPitchLogicIntakeTreeDates.lean "Rule30.DrumPitchLogicIntakeTreeDates") |
| [Three independent receipts on one Rule 30 orbit](pitch_logic_intake_triple/README.md) | [drum_pitch_logic_intake_triple.py](pitch_logic_intake_triple/drum_pitch_logic_intake_triple.py) | [1 of 5](../../Rule30/DrumPitchLogicIntakeTripleRoute.lean "Rule30.DrumPitchLogicIntakeTripleRoute") |
| [Nine physical outputs with a constant slot length](pitch_logic_nine/README.md) | [drum_pitch_logic_nine.py](pitch_logic_nine/drum_pitch_logic_nine.py) | [1 of 6](../../Rule30/PentaTollSwiftNine.lean "Rule30.PentaTollSwiftNine") |
| [A physical selector with unconditional return](pitch_logic_selector/README.md) | [drum_pitch_logic_selector.py](pitch_logic_selector/drum_pitch_logic_selector.py) | [1 of 9](../../Rule30/DrumPitchLogicTable.lean "Rule30.DrumPitchLogicTable") |
| [Two live cells can load or mask a register bit](pitch_port/README.md) | [drum_pitch_port.py](pitch_port/drum_pitch_port.py) | [1 of 2](../../Rule30/DrumPitchPort.lean "Rule30.DrumPitchPort") |
| [A selected lamp can cross arbitrary blank slots](pitch_shadow/README.md) | [drum_pitch_shadow.py](pitch_shadow/drum_pitch_shadow.py) | [1 of 5](../../Rule30/DrumPitchShadowAddress.lean "Rule30.DrumPitchShadowAddress") |
| [Two writable arrival cells](pitch_socket/README.md) | [drum_pitch_socket.py](pitch_socket/drum_pitch_socket.py) | [1 of 7](../../Rule30/DrumPitchSocket.lean "Rule30.DrumPitchSocket") |
| [Two deliveries with quiet intervals](pocket/README.md) | [drum_pocket.py](pocket/drum_pocket.py) | [1 of 9](../../Rule30/DrumPocketAffine.lean "Rule30.DrumPocketAffine") |
