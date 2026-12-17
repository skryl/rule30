# Counter instructions, zero tests and bounded simulations

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Bounded two-counter halting with a stationary detector](barrington/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find TWO_BARRINGTON
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Checking a two-counter simulation at nine pairs of inputs](affine/README.md) | [two_affine.py](affine/two_affine.py) | [1 of 9](../../Rule30/TwoAffineGrid.lean "Rule30.TwoAffineGrid") |
| [A write chooses the next bank’s address](banks/README.md) | [two_banks.py](banks/two_banks.py) | [1 of 2](../../Rule30/TwoBanks.lean "Rule30.TwoBanks") |
| [Bounded two-counter halting with a stationary detector](barrington/README.md) | [two_barrington.py](barrington/two_barrington.py) | [1 of 9](../../Rule30/TwoBarringtonMachine.lean "Rule30.TwoBarringtonMachine") |
| [Four signals and a stationary Rule 30 detector](column/README.md) | [two_column.py](column/two_column.py) | [1 of 4](../../Rule30/TwoColumnMarker.lean "Rule30.TwoColumnMarker") |
| [A finite stationary simulation through five labels](column_blind/README.md) | [two_column_five.py](column_blind/two_column_five.py) | [Open](../../Rule30/TwoColumnBlindInput.lean "Rule30.TwoColumnBlindInput") |
| [How much can one counter grow before a first halt?](column_height/README.md) | — | [1 of 9](../../Rule30/TwoColumnHeightInput.lean "Rule30.TwoColumnHeightInput") |
| [One stationary halt word for arbitrary two-counter tables](column_machine/README.md) | [two_column_machine.py](column_machine/two_column_machine.py) | [1 of 8](../../Rule30/TwoColumnMachine.lean "Rule30.TwoColumnMachine") |
| [Composing two-counter programs across control regions](column_regions/README.md) | [two_column_regions.py](column_regions/two_column_regions.py) | [1 of 6](../../Rule30/TwoColumnRegionFive.lean "Rule30.TwoColumnRegionFive") |
| [Exact stationary inputs for every three-label table](column_route/README.md) | — | [1 of 10](../../Rule30/TwoColumnRouteInput.lean "Rule30.TwoColumnRouteInput") |
| [Smaller stationary inputs with programmable instructions](column_sheet/README.md) | [two_column_sheet.py](column_sheet/two_column_sheet.py) | [1 of 10](../../Rule30/TwoColumnSheetPath.lean "Rule30.TwoColumnSheetPath") |
| [A quadratic first-halt cutoff at six labels](column_transfer/README.md) | — | [1 of 13](../../Rule30/TwoColumnTransferBound.lean "Rule30.TwoColumnTransferBound") |
| [Complete stationary inputs for all two-label counter machines](column_twin/README.md) | — | [1 of 8](../../Rule30/TwoColumnTwinInput.lean "Rule30.TwoColumnTwinInput") |
| [A two-counter equality machine with an exact stationary halt signal](compare/README.md) | [two_compare.py](compare/two_compare.py) | [1 of 6](../../Rule30/TwoCompareInput.lean "Rule30.TwoCompareInput") |
| [The two-counter route to Rule 30 universality](counter/README.md) | [two_affine_find.py](counter/two_affine_find.py) | [1 of 4](../../Rule30/TwoMachine.lean "Rule30.TwoMachine") |
| [A physical transfer between two base-four counters](duplex/README.md) | [two_duplex.py](duplex/two_duplex.py) | [1 of 5](../../Rule30/TwoDuplexSource.lean "Rule30.TwoDuplexSource") |
| [Opposite arithmetic on the same physical Y register](duplex_signed/README.md) | [two_duplex_signed.py](duplex_signed/two_duplex_signed.py) | [1 of 5](../../Rule30/TwoDuplexSignInput.lean "Rule30.TwoDuplexSignInput") |
| [Two counters from one pulse and an expanding distance](expand/README.md) | [two_expand.py](expand/two_expand.py) | [1 of 7](../../Rule30/TwoExpandLine.lean "Rule30.TwoExpandLine") |
| [Rule 30 transport at all three expansion rates](expand_flight/README.md) | [two_expand_flight.py](expand_flight/two_expand_flight.py) | [1 of 3](../../Rule30/TwoExpandSpeed.lean "Rule30.TwoExpandSpeed") |
| [A stationary pulse at the next two-counter event](expand_signal/README.md) | [two_expand_signal.py](expand_signal/two_expand_signal.py) | [1 of 9](../../Rule30/TwoExpandSignalEdit.lean "Rule30.TwoExpandSignalEdit") |
| [A successor record and a separate physical halt signal](expand_signal_halt/README.md) | [two_expand_signal_halt.py](expand_signal_halt/two_expand_signal_halt.py) | [1 of 7](../../Rule30/TwoExpandSignalCause.lean "Rule30.TwoExpandSignalCause") |
| [One pulse identifies both counters and the next label](expand_signal_record/README.md) | [two_expand_signal_record.py](expand_signal_record/two_expand_signal_record.py) | [1 of 5](../../Rule30/TwoExpandSignalRecord.lean "Rule30.TwoExpandSignalRecord") |
| [A measured magnitude sets the duration of the next countdown](five_arrival/README.md) | [two_five_arrival.py](five_arrival/two_five_arrival.py) | [1 of 4](../../Rule30/TwoFiveVelocityPulse.lean "Rule30.TwoFiveVelocityPulse") |
| [A variable interval controls a second physical write](five_carry/README.md) | [two_five_carry.py](five_carry/two_five_carry.py) | [1 of 6](../../Rule30/TwoFiveVelocityCarryLive.lean "Rule30.TwoFiveVelocityCarryLive") |
| [Computing a finite exterior for an infinite five-state program](five_device_period/README.md) | — | [1 of 3](../../Rule30/TwoFiveDevicePeriod.lean "Rule30.TwoFiveDevicePeriod") |
| [Periodic programs and their finite prefixes](five_device_stream/README.md) | [two_five_device_stream.py](five_device_stream/two_five_device_stream.py) | — |
| [A conditional subtraction with a stationary joint-zero alarm](five_joint/README.md) | [two_five_joint.py](five_joint/two_five_joint.py) | [Open](../../Rule30/TwoFiveJointMachine.lean "Rule30.TwoFiveJointMachine") |
| [All five-state updates and a 26-tick path test](five_maps/README.md) | [two_five_maps.py](five_maps/two_five_maps.py) | [1 of 8](../../Rule30/TwoFiveMaps.lean "Rule30.TwoFiveMaps") |
| [A physical consumer for the stationary multiplexer](five_mux/README.md) | [two_five_mux.py](five_mux/two_five_mux.py) | [Open](../../Rule30/TwoFiveMuxSocket.lean "Rule30.TwoFiveMuxSocket") |
| [A stationary five-way arithmetic return](five_pass/README.md) | [two_five_pass.py](five_pass/two_five_pass.py) | [Open](../../Rule30/TwoFiveWrittenOrbit.lean "Rule30.TwoFiveWrittenOrbit") |
| [One live decision changes an unbounded transfer](five_rate/README.md) | [two_five_rate.py](five_rate/two_five_rate.py) | [1 of 6](../../Rule30/TwoFiveRateSimulation.lean "Rule30.TwoFiveRateSimulation") |
| [A physical borrow launches the next geometric countdown](five_rearm/README.md) | [two_five_rearm.py](five_rearm/two_five_rearm.py) | [1 of 8](../../Rule30/TwoFiveRearmEdit.lean "Rule30.TwoFiveRearmEdit") |
| [From raw cells to the five-state controller](five_receiver/README.md) | [two_five_receiver.py](five_receiver/two_five_receiver.py) | [Open](../../Rule30/TwoFiveGateTap.lean "Rule30.TwoFiveGateTap") |
| [Continuing after a variable working time](five_resume/README.md) | [two_five_resume.py](five_resume/two_five_resume.py) | [1 of 7](../../Rule30/TwoFiveVelocityChain.lean "Rule30.TwoFiveVelocityChain") |
| [Literal controlled writes and a stationary two-operand loop](five_toffoli/README.md) | [two_five_toffoli.py](five_toffoli/two_five_toffoli.py) | [1 of 5](../../Rule30/TwoFiveToffoliArithmetic.lean "Rule30.TwoFiveToffoliArithmetic") |
| [A physical borrow selects growth and returns to the origin](five_velocity/README.md) | [two_five_velocity.py](five_velocity/two_five_velocity.py) | [1 of 7](../../Rule30/TwoFiveVelocityEdit.lean "Rule30.TwoFiveVelocityEdit") |
| [A just-written digit controls the next subtraction](five_written/README.md) | [two_five_written.py](five_written/two_five_written.py) | [1 of 6](../../Rule30/TwoFiveWrittenCausal.lean "Rule30.TwoFiveWrittenCausal") |
| [A live geometric zero controls two physical outputs](five_zero/README.md) | [two_five_zero.py](five_zero/two_five_zero.py) | [Open](../../Rule30/TwoFiveZeroMachine.lean "Rule30.TwoFiveZeroMachine") |
| [A two-counter halving machine with a stationary halt word](halve/README.md) | [two_halve.py](halve/two_halve.py) | [1 of 4](../../Rule30/TwoHalveMachine.lean "Rule30.TwoHalveMachine") |
| [Every update of a nine-state Rule 30 packet](nine/README.md) | [two_nine.py](nine/two_nine.py) | [1 of 5](../../Rule30/TwoNineLibrary.lean "Rule30.TwoNineLibrary") |
| [A stationary alarm for all 512 nine-state predicates](nine_alarm/README.md) | [two_nine_alarm.py](nine_alarm/two_nine_alarm.py) | [1 of 4](../../Rule30/TwoNineSense.lean "Rule30.TwoNineSense") |
| [A live nine-state decision can debit an arbitrary-width bank](nine_debit/README.md) | [two_nine_debit.py](nine_debit/two_nine_debit.py) | [1 of 4](../../Rule30/DoubleTapePentDebitBank.lean "Rule30.DoubleTapePentDebitBank") |
| [Why a three-bit register cannot directly add a ninth state](nine_holly/README.md) | — | [Open](../../Rule30/HiddenTileHollyEdge.lean "Rule30.HiddenTileHollyEdge") |
| [Two live trits on one 559-tick clock](nine_pair/README.md) | [two_nine_pair.py](nine_pair/two_nine_pair.py) | [1 of 3](../../Rule30/TwoNineArithmetic.lean "Rule30.TwoNineArithmetic") |
| [Two trits from four literal input cells](nine_port/README.md) | [two_nine_port.py](nine_port/two_nine_port.py) | [1 of 5](../../Rule30/TwoNinePort.lean "Rule30.TwoNinePort") |
| [Programmable exits for a two-counter machine](program/README.md) | [two_program.py](program/two_program.py) | [1 of 4](../../Rule30/TwoProgramInput.lean "Rule30.TwoProgramInput") |
| [Three stationary loops on the one-bit mixer](quick/README.md) | [two_quick.py](quick/two_quick.py) | [1 of 7](../../Rule30/TwoQuickProgram.lean "Rule30.TwoQuickProgram") |
| [Sharp small readouts for the stationary counter mixer](quick_sparse/README.md) | [two_quick_sparse.py](quick_sparse/two_quick_sparse.py) | [1 of 5](../../Rule30/TwoQuickSparse.lean "Rule30.TwoQuickSparse") |
| [Four arithmetic instructions suffice](quotient/README.md) | [two_quotient.py](quotient/two_quotient.py) | [1 of 8](../../Rule30/TwoPrime.lean "Rule30.TwoPrime") |
| [A written binary result selects the next signed operation](renew_binary/README.md) | [two_renew_binary.py](renew_binary/two_renew_binary.py) | [Open](../../Rule30/TwoRenewBinary.lean "Rule30.TwoRenewBinary") |
| [A written digit of Y can reverse the next operation on X](renew_chain/README.md) | [two_renew_chain.py](renew_chain/two_renew_chain.py) | [Open](../../Rule30/TwoRenewChain.lean "Rule30.TwoRenewChain") |
| [Compressed first common zero](renew_compare/README.md) | [two_renew_compare.py](renew_compare/two_renew_compare.py) | [Open](../../Rule30/TwoRenewCompare.lean "Rule30.TwoRenewCompare") |
| [Repeated signed arithmetic on written digits](renew_pipeline/README.md) | [two_renew_pipeline.py](renew_pipeline/two_renew_pipeline.py) | [Open](../../Rule30/TwoRenewPipeline.lean "Rule30.TwoRenewPipeline") |
| [A comparator selects signed arithmetic and a later zero test](renew_sign/README.md) | [two_renew_sign.py](renew_sign/two_renew_sign.py) | [Open](../../Rule30/TwoRenewSign.lean "Rule30.TwoRenewSign") |
| [First common zero of two reloading counters](renewal/README.md) | [two_renewal.py](renewal/two_renewal.py) | [Open](../../Rule30/TwoRenewal.lean "Rule30.TwoRenewal") |
| [Two zero tests at one site](unary/README.md) | [two_unary.py](unary/two_unary.py) | [1 of 5](../../Rule30/TwoUnary.lean "Rule30.TwoUnary") |
