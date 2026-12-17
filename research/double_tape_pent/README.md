# Five-state controllers and stationary readout

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [A stationary five-state controller](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find DOUBLE_TAPE_PENT
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Four successive debits and a five-state handoff](arithmetic/README.md) | [double_tape_pent_arithmetic.py](arithmetic/double_tape_pent_arithmetic.py) | [Open](../../Rule30/DoubleTapePentOptimal.lean "Rule30.DoubleTapePentOptimal") |
| [A one-site two-counter alarm](beat/README.md) | [double_tape_pent_beat.py](beat/double_tape_pent_beat.py) | [Open](../../Rule30/DoubleTapePentBeatMinimal.lean "Rule30.DoubleTapePentBeatMinimal") |
| [An unbounded train of physical borrow commands](carry/README.md) | [double_tape_pent_carry.py](carry/double_tape_pent_carry.py) | [1 of 4](../../Rule30/DoubleTapePentRewriteWatch.lean "Rule30.DoubleTapePentRewriteWatch") |
| [Fixed command and answer sites for bounded two-counter tests](circuit/README.md) | [double_tape_pent_circuit.py](circuit/double_tape_pent_circuit.py) | [1 of 2](../../Rule30/DoubleTapePentMachine.lean "Rule30.DoubleTapePentMachine") |
| [All 3,125 maps share one zero sample](column/README.md) | [double_tape_pent_column.py](column/double_tape_pent_column.py) | [1 of 7](../../Rule30/DoubleTapePentColumn.lean "Rule30.DoubleTapePentColumn") |
| [Carry from a data write to the next remote command](debit/README.md) | [double_tape_pent_debit.py](debit/double_tape_pent_debit.py) | [1 of 5](../../Rule30/DoubleTapePentRewritePass.lean "Rule30.DoubleTapePentRewritePass") |
| [All five stationary outputs on one vertical column](five_read/README.md) | [double_tape_pent_five_read.py](five_read/double_tape_pent_five_read.py) | [1 of 6](../../Rule30/DoubleTapePentFiveTrack.lean "Rule30.DoubleTapePentFiveTrack") |
| [Direct stationary readings of five-state Rule 30 programs](flash/README.md) | [double_tape_pent_flash.py](flash/double_tape_pent_flash.py) | [1 of 2](../../Rule30/DoubleTapePentFlashArithmetic.lean "Rule30.DoubleTapePentFlashArithmetic") |
| [Five returning phases across blank intervals](front/README.md) | [double_tape_pent_front.py](front/double_tape_pent_front.py) | [Open](../../Rule30/DoubleTapePentFrontEdit.lean "Rule30.DoubleTapePentFrontEdit") |
| [A stationary five-state controller](overview/README.md) | [double_tape_pent.py](overview/double_tape_pent.py) | [Open](../../Rule30/DoubleTapePent.lean "Rule30.DoubleTapePent") |
| [Twelve literals per stationary pass](parcel/README.md) | [double_tape_pent_parcel.py](parcel/double_tape_pent_parcel.py) | [Open](../../Rule30/DoubleTapePentParcelPair.lean "Rule30.DoubleTapePentParcelPair") |
| [One quotient digit feeds the next arithmetic step](prime/README.md) | [double_tape_pent_prime.py](prime/double_tape_pent_prime.py) | [Open](../../Rule30/DoubleTapePentPrimeAlarm.lean "Rule30.DoubleTapePentPrimeAlarm") |
| [Four readings of site −535 detect every zero output](pulse/README.md) | [double_tape_pent_pulse.py](pulse/double_tape_pent_pulse.py) | [1 of 4](../../Rule30/DoubleTapePentPulse.lean "Rule30.DoubleTapePentPulse") |
| [A quotient digit comes home on every pass](radix/README.md) | [double_tape_pent_radix.py](radix/double_tape_pent_radix.py) | [Open](../../Rule30/DoubleTapePentRadixAlarmEdit.lean "Rule30.DoubleTapePentRadixAlarmEdit") |
| [A one-column halt test for the two-slot cyclic tag orbit](radix_clock/README.md) | [double_tape_pent_radix_clock.py](radix_clock/double_tape_pent_radix_clock.py) | [1 of 2](../../Rule30/DoubleTapePentPulse.lean "Rule30.DoubleTapePentPulse") |
| [Three regenerated commands for a three-bit register](radix_commands/README.md) | [double_tape_pent_radix_commands.py](radix_commands/double_tape_pent_radix_commands.py) | [Open](../../Rule30/DoubleTapePentRadixCommands.lean "Rule30.DoubleTapePentRadixCommands") |
| [Two generated pins, one serial port and a cyclic tag alarm](radix_fifo/README.md) | [double_tape_pent_radix_fifo.py](radix_fifo/double_tape_pent_radix_fifo.py) | [Open](../../Rule30/DoubleTapePentRadixFifoExample.lean "Rule30.DoubleTapePentRadixFifoExample") |
| [A generated quotient digit becomes a later west input](radix_intake/README.md) | [double_tape_pent_radix_intake.py](radix_intake/double_tape_pent_radix_intake.py) | [Open](../../Rule30/DoubleTapePentRadixIntakeAlarm.lean "Rule30.DoubleTapePentRadixIntakeAlarm") |
| [A generated digit writes the next scan command](radix_opcode/README.md) | [double_tape_pent_radix_opcode.py](radix_opcode/double_tape_pent_radix_opcode.py) | [Open](../../Rule30/DoubleTapePentRadixOpcode.lean "Rule30.DoubleTapePentRadixOpcode") |
| [Two independent generated writes on one stationary return](radix_pair/README.md) | [double_tape_pent_radix_pair.py](radix_pair/double_tape_pent_radix_pair.py) | [Open](../../Rule30/DoubleTapePentRadixPair.lean "Rule30.DoubleTapePentRadixPair") |
| [A reusable pair of serial inputs at site −256](radix_register/README.md) | [double_tape_pent_radix_register.py](radix_register/double_tape_pent_radix_register.py) | [Open](../../Rule30/DoubleTapePentRadixRegisterExample.lean "Rule30.DoubleTapePentRadixRegisterExample") |
| [Consecutive causal reads at one site](radix_serial/README.md) | [double_tape_pent_radix_serial.py](radix_serial/double_tape_pent_radix_serial.py) | [Open](../../Rule30/DoubleTapePentRadixSerialExample.lean "Rule30.DoubleTapePentRadixSerialExample") |
| [Seven serial contacts for a cyclic tag step](radix_seven/README.md) | [double_tape_pent_radix_seven.py](radix_seven/double_tape_pent_radix_seven.py) | [1 of 2](../../Rule30/HiddenTileHollyQueue.lean "Rule30.HiddenTileHollyQueue") |
| [Two writes steer the next cyclic tag insertion](radix_shift/README.md) | [double_tape_pent_radix_shift.py](radix_shift/double_tape_pent_radix_shift.py) | [Open](../../Rule30/DoubleTapePentRadixShiftCompare.lean "Rule30.DoubleTapePentRadixShiftCompare") |
| [Three serial writes in one stationary return](radix_three/README.md) | [double_tape_pent_radix_three.py](radix_three/double_tape_pent_radix_three.py) | [Open](../../Rule30/DoubleTapePentRadixThree.lean "Rule30.DoubleTapePentRadixThree") |
| [Three successive writes and a live cyclic tag branch](radix_triple/README.md) | [double_tape_pent_radix_triple.py](radix_triple/double_tape_pent_radix_triple.py) | [Open](../../Rule30/DoubleTapePentRadixTripleExample.lean "Rule30.DoubleTapePentRadixTripleExample") |
| [Two simultaneous inputs on the quiet cyclic tag orbit](radix_triple_cube/README.md) | [double_tape_pent_radix_triple_cube.py](radix_triple_cube/double_tape_pent_radix_triple_cube.py) | [Open](../../Rule30/DoubleTapePentRadixTripleCubeThree.lean "Rule30.DoubleTapePentRadixTripleCubeThree") |
| [A live head admits two independent streams](radix_triple_stream/README.md) | [double_tape_pent_radix_triple_stream.py](radix_triple_stream/double_tape_pent_radix_triple_stream.py) | [Open](../../Rule30/DoubleTapePentRadixTripleStreamHead.lean "Rule30.DoubleTapePentRadixTripleStreamHead") |
| [Five live states and one fixed terminal word](report/README.md) | [double_tape_pent_report.py](report/double_tape_pent_report.py) | [1 of 5](../../Rule30/DoubleTapePentReportCode.lean "Rule30.DoubleTapePentReportCode") |
| [A returning phase rewrites a distant command](rewrite/README.md) | [double_tape_pent_rewrite.py](rewrite/double_tape_pent_rewrite.py) | [Open](../../Rule30/DoubleTapePentRewriteChain.lean "Rule30.DoubleTapePentRewriteChain") |
| [Terminal alarm for remote rewrites](rewrite_report/README.md) | [double_tape_pent_rewrite_report.py](rewrite_report/double_tape_pent_rewrite_report.py) | [Open](../../Rule30/DoubleTapePentRewriteReportCode.lean "Rule30.DoubleTapePentRewriteReportCode") |
| [Reading every remote rewrite](rewrite_watch/README.md) | [double_tape_pent_rewrite_watch.py](rewrite_watch/double_tape_pent_rewrite_watch.py) | [1 of 2](../../Rule30/DoubleTapePentRewriteWatchRun.lean "Rule30.DoubleTapePentRewriteWatchRun") |
| [Both outputs of a full adder return as operands](saved/README.md) | [double_tape_pent_saved.py](saved/double_tape_pent_saved.py) | [1 of 8](../../Rule30/DoubleTapePentSavedFeedback.lean "Rule30.DoubleTapePentSavedFeedback") |
| [Feeding one arithmetic result into another](serial_add/README.md) | [double_tape_pent_serial_add.py](serial_add/double_tape_pent_serial_add.py) | [1 of 2](../../Rule30/DoubleTapePentSerialAdd.lean "Rule30.DoubleTapePentSerialAdd") |
| [A generated singleton and the site-2 clock](tag/README.md) | [double_tape_pent_tag.py](tag/double_tape_pent_tag.py) | [Open](../../Rule30/DoubleTapePentTagEdit.lean "Rule30.DoubleTapePentTagEdit") |
| [Selective reports during five-state Rule 30 execution](tempo/README.md) | [double_tape_pent_tempo.py](tempo/double_tape_pent_tempo.py) | [Open](../../Rule30/DoubleTapePentTempoCode.lean "Rule30.DoubleTapePentTempoCode") |
| [A five-state alarm that can fire again](watch/README.md) | [double_tape_pent_watch.py](watch/double_tape_pent_watch.py) | [1 of 11](../../Rule30/DoubleTapePentWatchProgram.lean "Rule30.DoubleTapePentWatchProgram") |
