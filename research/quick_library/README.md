# Arithmetic, switching and stored operands

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Two stored inputs drive the stationary mixer](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find QUICK_LIBRARY
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Repeated sweeps of a moving tape](braid/README.md) | [quick_library_braid.py](braid/quick_library_braid.py) | [1 of 15](../../Rule30/QuickLibraryBraidRun.lean "Rule30.QuickLibraryBraidRun") |
| [A written bit selects the next gate on an unbounded scan](chain/README.md) | [quick_library_chain.py](chain/quick_library_chain.py) | [1 of 13](../../Rule30/QuickLibraryChainSelect.lean "Rule30.QuickLibraryChainSelect") |
| [A computed bit chooses a record at arbitrary distance](courier/README.md) | [quick_library_courier.py](courier/quick_library_courier.py) | [1 of 10](../../Rule30/QuickLibraryCourierLaunch.lean "Rule30.QuickLibraryCourierLaunch") |
| [One station reads a table at a computed address](lookup/README.md) | [quick_library_lookup.py](lookup/quick_library_lookup.py) | [1 of 7](../../Rule30/QuickLibraryLookup.lean "Rule30.QuickLibraryLookup") |
| [Two stored inputs drive the stationary mixer](overview/README.md) | [quick_library.py](overview/quick_library.py) | [Open](../../Rule30/QuickLibraryCode.lean "Rule30.QuickLibraryCode") |
| [A running count sets the time of a stationary pulse](pace/README.md) | [quick_library_pace.py](pace/quick_library_pace.py) | [1 of 7](../../Rule30/QuickLibraryPace.lean "Rule30.QuickLibraryPace") |
| [A stationary reader that writes its next control](pulse/README.md) | [quick_library_pulse.py](pulse/quick_library_pulse.py) | [1 of 6](../../Rule30/QuickLibraryPulseCycle.lean "Rule30.QuickLibraryPulseCycle") |
| [Both members of a pair survive a register reset](pulse_deck/README.md) | [quick_library_pulse_deck.py](pulse_deck/quick_library_pulse_deck.py) | [Open](../../Rule30/QuickLibraryPulseDeckStream.lean "Rule30.QuickLibraryPulseDeckStream") |
| [Two distant inputs reach consecutive probes](pulse_loop/README.md) | [quick_library_pulse_loop.py](pulse_loop/quick_library_pulse_loop.py) | [1 of 5](../../Rule30/QuickLibraryPulseTrace.lean "Rule30.QuickLibraryPulseTrace") |
| [Two stored writes open a scan of growing memory](rank/README.md) | [quick_library_rank.py](rank/quick_library_rank.py) | [1 of 17](../../Rule30/QuickLibraryRankStartGate.lean "Rule30.QuickLibraryRankStartGate") |
| [A switch can retain a write or discard it](seal/README.md) | [quick_library_seal.py](seal/quick_library_seal.py) | [1 of 8](../../Rule30/QuickLibrarySealCard.lean "Rule30.QuickLibrarySealCard") |
| [A computed bit steers a marker in either direction](steer/README.md) | [quick_library_steer.py](steer/quick_library_steer.py) | [1 of 6](../../Rule30/QuickLibrarySteerAlarm.lean "Rule30.QuickLibrarySteerAlarm") |
| [A stationary receiver can distinguish two incoming symbols](steer_duet/README.md) | [quick_library_steer_duet.py](steer_duet/quick_library_steer_duet.py) | [1 of 7](../../Rule30/QuickLibrarySteerDuetMotion.lean "Rule30.QuickLibrarySteerDuetMotion") |
| [A five-tick clock receives a NOR result from any distance](steer_fifth/README.md) | [quick_library_steer_fifth.py](steer_fifth/quick_library_steer_fifth.py) | [1 of 5](../../Rule30/QuickLibrarySteerFifthNor.lean "Rule30.QuickLibrarySteerFifthNor") |
| [One stationary input gates a second station](steer_picket/README.md) | [quick_library_steer_picket.py](steer_picket/quick_library_steer_picket.py) | [1 of 5](../../Rule30/QuickLibrarySteerPicketClock.lean "Rule30.QuickLibrarySteerPicketClock") |
| [Two selective hops through stationary sites](steer_picket_cascade/README.md) | [quick_library_steer_picket_cascade.py](steer_picket_cascade/quick_library_steer_picket_cascade.py) | [1 of 6](../../Rule30/QuickLibrarySteerPicketCascadeLive.lean "Rule30.QuickLibrarySteerPicketCascadeLive") |
| [A computable deadline for a clock alarm](steer_picket_cutoff/README.md) | — | [1 of 4](../../Rule30/QuickLibrarySteerPicketCutoffDistance.lean "Rule30.QuickLibrarySteerPicketCutoffDistance") |
| [Only the exact background can remain sensitive forever](steer_picket_rim/README.md) | [quick_library_steer_picket_rim.py](steer_picket_rim/quick_library_steer_picket_rim.py) | [1 of 7](../../Rule30/QuickLibrarySteerPicketRimRigid.lean "Rule30.QuickLibrarySteerPicketRimRigid") |
| [How quiet must a clock receiver stay?](steer_picket_vault/README.md) | [quick_library_steer_picket_vault.py](steer_picket_vault/quick_library_steer_picket_vault.py) | [1 of 6](../../Rule30/QuickLibrarySteerPicketVaultStrip.lean "Rule30.QuickLibrarySteerPicketVaultStrip") |
| [One command crosses thirteen stationary gaps](steer_picket_wave/README.md) | [quick_library_steer_picket_wave.py](steer_picket_wave/quick_library_steer_picket_wave.py) | [1 of 5](../../Rule30/QuickLibrarySteerPicketWaveDistance.lean "Rule30.QuickLibrarySteerPicketWaveDistance") |
| [Six ticks per Boolean instruction, with a stationary alarm](steer_raw_gate/README.md) | [quick_library_steer_raw_gate.py](steer_raw_gate/quick_library_steer_raw_gate.py) | [1 of 10](../../Rule30/QuickLibrarySteerRawGateTable.lean "Rule30.QuickLibrarySteerRawGateTable") |
| [A halt detector at one physical cell](steer_signal/README.md) | [quick_library_steer_signal.cjs](steer_signal/quick_library_steer_signal.cjs) · [quick_library_steer_signal.py](steer_signal/quick_library_steer_signal.py) | [1 of 3](../../Rule30/QuickLibrarySteerSignalRead.lean "Rule30.QuickLibrarySteerSignalRead") |
| [An indefinitely waiting stationary receiver](steer_standby/README.md) | [quick_library_steer_standby.py](steer_standby/quick_library_steer_standby.py) | [1 of 6](../../Rule30/QuickLibrarySteerStandbyClock.lean "Rule30.QuickLibrarySteerStandbyClock") |
| [Reading an untouched eastern region](steer_standby_tap/README.md) | [quick_library_steer_standby_tap.py](steer_standby_tap/quick_library_steer_standby_tap.py) | [1 of 3](../../Rule30/QuickLibrarySteerStandbyTapAlarm.lean "Rule30.QuickLibrarySteerStandbyTapAlarm") |
| [How long can a receiver monitor the east?](steer_standby_tap_bound/README.md) | [quick_library_steer_standby_tap_bound.py](steer_standby_tap_bound/quick_library_steer_standby_tap_bound.py) | [1 of 3](../../Rule30/QuickLibrarySteerStandbyTapBoundRanks.lean "Rule30.QuickLibrarySteerStandbyTapBoundRanks") |
| [Computing on the return journey](steer_switch/README.md) | [quick_library_steer_switch.py](steer_switch/quick_library_steer_switch.py) | [1 of 9](../../Rule30/QuickLibrarySteerSwitchTable.lean "Rule30.QuickLibrarySteerSwitchTable") |
| [A moving register can silence or break a stationary clock](steer_switch_bell/README.md) | [quick_library_steer_switch_bell.py](steer_switch_bell/quick_library_steer_switch_bell.py) | [1 of 6](../../Rule30/QuickLibrarySteerSwitchBellMovie.lean "Rule30.QuickLibrarySteerSwitchBellMovie") |
| [A growing word steers its own return](steer_word/README.md) | [quick_library_steer_word.py](steer_word/quick_library_steer_word.py) | [1 of 6](../../Rule30/QuickLibrarySteerRead.lean "Rule30.QuickLibrarySteerRead") |
| [A stored bit chooses an address on every return](study_return/README.md) | [quick_library_return.py](study_return/quick_library_return.py) | [Open](../../Rule30/QuickLibraryAlarm.lean "Rule30.QuickLibraryAlarm") |
| [A returning tape of independent half adders](train/README.md) | [quick_library_train.py](train/quick_library_train.py) · [quick_library_train_program.py](train/quick_library_train_program.py) | [1 of 3](../../Rule30/QuickLibraryProgramData.lean "Rule30.QuickLibraryProgramData") |
