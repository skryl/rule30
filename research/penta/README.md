# Encoding two counters with five binary appendants

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Five binary appendants suffice for two counters](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find PENTA
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Both generated singletons control one common physical alarm](bridge/README.md) | [penta_bridge.py](bridge/penta_bridge.py) | — |
| [One common alarm time for every slot](chorus/README.md) | [penta_chorus.py](chorus/penta_chorus.py) | [1 of 7](../../Rule30/PentaChorusBound.lean "Rule30.PentaChorusBound") |
| [Five-phase feedback through literal cell assignments](cord/README.md) | [penta_cord.py](cord/penta_cord.py) | [1 of 6](../../Rule30/PentaCordSource.lean "Rule30.PentaCordSource") |
| [Two counters on a one-bit scan controller](counter/README.md) | [penta_counter.py](counter/penta_counter.py) | [1 of 7](../../Rule30/PentaCounter.lean "Rule30.PentaCounter") |
| [Autonomous transmission between two register positions](delay/README.md) | [penta_delay.py](delay/penta_delay.py) | [1 of 6](../../Rule30/TwoFeedbackFive.lean "Rule30.TwoFeedbackFive") |
| [A one-site alarm for the first differing record](difference/README.md) | [penta_difference.py](difference/penta_difference.py) | [1 of 11](../../Rule30/PentaDifferenceCode.lean "Rule30.PentaDifferenceCode") |
| [An output bit feeds the phase register](drive/README.md) | [penta_drive.py](drive/penta_drive.py) | [1 of 4](../../Rule30/PentaDriveWire.lean "Rule30.PentaDriveWire") |
| [One repeating five-phase circuit with affine external delays](drum/README.md) | [penta_drum.py](drum/penta_drum.py) | [1 of 5](../../Rule30/PentaDrumMatch.lean "Rule30.PentaDrumMatch") |
| [All two-bit inputs on one physical equality gate](equal/README.md) | [penta_equal.py](equal/penta_equal.py) | [1 of 8](../../Rule30/PentaEqualSource.lean "Rule30.PentaEqualSource") |
| [An arbitrarily late pair of echoes](equal_late/README.md) | [penta_equal_late.py](equal_late/penta_equal_late.py) | [1 of 5](../../Rule30/FlareEchoDelay.lean "Rule30.FlareEchoDelay") |
| [A generated signal survives the loss of its first wake](equal_retry/README.md) | [penta_equal_retry.py](equal_retry/penta_equal_retry.py) | [1 of 7](../../Rule30/FlareEchoCut.lean "Rule30.FlareEchoCut") |
| [Three chances on the same receiver](equal_trio/README.md) | [penta_equal_trio.py](equal_trio/penta_equal_trio.py) | [1 of 7](../../Rule30/PentaEqualTrioLoss.lean "Rule30.PentaEqualTrioLoss") |
| [Reflected feedback to a three-way read head](fold/README.md) | [penta_fold.py](fold/penta_fold.py) | [1 of 10](../../Rule30/PentaFoldEnd.lean "Rule30.PentaFoldEnd") |
| [Two sweeps on one moving bit and a stationary clock](heddle/README.md) | [penta_heddle.py](heddle/penta_heddle.py) | [1 of 8](../../Rule30/PentaHeddleCausal.lean "Rule30.PentaHeddleCausal") |
| [A stationary alarm fed by a three-way signal](input/README.md) | [penta_input.py](input/penta_input.py) | [1 of 15](../../Rule30/PentaInputCone.lean "Rule30.PentaInputCone") |
| [All commands and writes on one ray after startup](keel/README.md) | [penta_keel.py](keel/penta_keel.py) | [1 of 7](../../Rule30/PentaKeelPatch.lean "Rule30.PentaKeelPatch") |
| [A single physical bit changes the entire pending queue](keel_edit/README.md) | [penta_keel_edit.py](keel_edit/penta_keel_edit.py) | [1 of 8](../../Rule30/PentaKeelVeto.lean "Rule30.PentaKeelVeto") |
| [A single generated bit controls a comparison](lever/README.md) | [penta_lever.py](lever/penta_lever.py) | [1 of 10](../../Rule30/PentaLeverSignal.lean "Rule30.PentaLeverSignal") |
| [One shared stationary gate for XOR and NAND](logic/README.md) | [penta_logic.py](logic/penta_logic.py) | [1 of 6](../../Rule30/PentaLogicAlarm.lean "Rule30.PentaLogicAlarm") |
| [A generated decision at the same site and time on both inputs](match/README.md) | [penta_match.py](match/penta_match.py) | [1 of 8](../../Rule30/PentaVeilRun.lean "Rule30.PentaVeilRun") |
| [A shared receiver responds to either one-bit input](match_tide/README.md) | [penta_match_tide.py](match_tide/penta_match_tide.py) | [1 of 11](../../Rule30/PentaMatchTideVerified.lean "Rule30.PentaMatchTideVerified") |
| [A receding mirror returns one stationary column to itself](mirror/README.md) | [penta_mirror.py](mirror/penta_mirror.py) · [penta_mirror_contact.py](mirror/penta_mirror_contact.py) | [1 of 9](../../Rule30/PentaMirrorSource.lean "Rule30.PentaMirrorSource") |
| [An ordinary Rule 30 clock controls fixed mirror stops](mirror_brake/README.md) | [penta_mirror_brake.py](mirror_brake/penta_mirror_brake.py) | [1 of 3](../../Rule30/PentaMirrorBrakeFixed.lean "Rule30.PentaMirrorBrakeFixed") |
| [Single-cell transmission by reflection](mirror_drift/README.md) | [penta_mirror_drift.py](mirror_drift/penta_mirror_drift.py) | [1 of 7](../../Rule30/PentaMirrorDriftPort.lean "Rule30.PentaMirrorDriftPort") |
| [One marked Rule 30 row times every reflection](mirror_roll/README.md) | [penta_mirror_roll.py](mirror_roll/penta_mirror_roll.py) | [1 of 6](../../Rule30/HiddenTile.lean "Rule30.HiddenTile") |
| [One free input cell, two generations, one stationary alarm](needle/README.md) | [penta_needle.py](needle/penta_needle.py) | [1 of 10](../../Rule30/PentaNeedleAlarm.lean "Rule30.PentaNeedleAlarm") |
| [Five binary appendants suffice for two counters](overview/README.md) | [penta_compiler.py](overview/penta_compiler.py) | [1 of 15](../../Rule30/PentaFixed.lean "Rule30.PentaFixed") |
| [A physical cyclic tag write pointer and a local alarm](parity/README.md) | [penta_parity.py](parity/penta_parity.py) | [1 of 6](../../Rule30/PentaParityAlarm.lean "Rule30.PentaParityAlarm") |
| [A fixed observation path exposes a limitation of the five-phase reader](path/README.md) | [penta_path.py](path/penta_path.py) | [1 of 5](../../Rule30/PentaPathArithmetic.lean "Rule30.PentaPathArithmetic") |
| [One timing rule for every generated symbol](pitch/README.md) | [penta_pitch.py](pitch/penta_pitch.py) | [1 of 14](../../Rule30/PentaPitchSource.lean "Rule30.PentaPitchSource") |
| [Two simultaneous readings on a return path](pitch_coil/README.md) | [penta_pitch_coil.py](pitch_coil/penta_pitch_coil.py) | — |
| [One shared line and a fixed alarm](pitch_monitor/README.md) | [penta_pitch_monitor.py](pitch_monitor/penta_pitch_monitor.py) | [1 of 8](../../Rule30/PentaPitchMonitor.lean "Rule30.PentaPitchMonitor") |
| [A Rule 30 row supplies both contact times](pitch_pilot/README.md) | [penta_pitch_pilot.py](pitch_pilot/penta_pitch_pilot.py) | — |
| [Feedback with one stored bit per western site](pitch_wire/README.md) | [penta_pitch_wire.py](pitch_wire/penta_pitch_wire.py) | [1 of 7](../../Rule30/PentaPitchWireLine.lean "Rule30.PentaPitchWireLine") |
| [The five-phase register now writes its own command bit](pivot/README.md) | [penta_pivot.py](pivot/penta_pivot.py) | [1 of 8](../../Rule30/PentaPivotTrace.lean "Rule30.PentaPivotTrace") |
| [One column, an unbounded temporal decoder](post/README.md) | [penta_post.py](post/penta_post.py) | [1 of 9](../../Rule30/PentaPostPulse.lean "Rule30.PentaPostPulse") |
| [No eventual periodic silence on the three zero-start readers](post_beat/README.md) | — | [1 of 5](../../Rule30/PentaPostMenu.lean "Rule30.PentaPostMenu") |
| [A finite-state obstruction on actual queue inputs](post_bell/README.md) | [penta_post_bell.py](post_bell/penta_post_bell.py) | [1 of 7](../../Rule30/PentaPostRule.lean "Rule30.PentaPostRule") |
| [How much memory the stationary decoder needs](post_meter/README.md) | [penta_post_meter.py](post_meter/penta_post_meter.py) | [1 of 9](../../Rule30/PentaPostRegister.lean "Rule30.PentaPostRegister") |
| [A stationary oscillator sees the first western difference](post_rhythm/README.md) | [penta_post_rhythm.py](post_rhythm/penta_post_rhythm.py) | [1 of 11](../../Rule30/PentaPostOscillator.lean "Rule30.PentaPostOscillator") |
| [A physical five-phase sweep](print/README.md) | [penta_print.py](print/penta_print.py) | [1 of 4](../../Rule30/PentaPrintGeneration.lean "Rule30.PentaPrintGeneration") |
| [The direct reports escape every slower eastward path](pulse_escape/README.md) | — | [1 of 6](../../Rule30/PentaPulse.lean "Rule30.PentaPulse") |
| [Memory needed to follow two actual queue heads](pursuit/README.md) | — | [1 of 5](../../Rule30/PentaPursuitLock.lean "Rule30.PentaPursuitLock") |
| [Wiring the output of one five-phase sweep to the next](rail/README.md) | [penta_rail.py](rail/penta_rail.py) | [1 of 10](../../Rule30/PentaRailSource.lean "Rule30.PentaRailSource") |
| [One raw cell per appointment, starting at zero](reed/README.md) | [penta_reed.py](reed/penta_reed.py) | [1 of 5](../../Rule30/PentaReedUniversal.lean "Rule30.PentaReedUniversal") |
| [Finding the address by comparing cells](sail/README.md) | [penta_sail.py](sail/penta_sail.py) | [1 of 4](../../Rule30/PentaSailRun.lean "Rule30.PentaSailRun") |
| [A generated head can take either value at the same read address](shade/README.md) | [penta_shade.py](shade/penta_shade.py) | [1 of 9](../../Rule30/PentaShadeUniversal.lean "Rule30.PentaShadeUniversal") |
| [A two-rule comparison with an alarm on generated data](slant/README.md) | [penta_slant.py](slant/penta_slant.py) | [1 of 18](../../Rule30/PentaSlantSignal.lean "Rule30.PentaSlantSignal") |
| [The register writes a command bit](splice/README.md) | [penta_splice.py](splice/penta_splice.py) | [1 of 5](../../Rule30/PentaSpliceJoin.lean "Rule30.PentaSpliceJoin") |
| [A stationary alarm after any finite sequence of generated commands](splice_bell/README.md) | [penta_splice_bell.py](splice_bell/penta_splice_bell.py) | [1 of 8](../../Rule30/PentaSpliceBellSimulation.lean "Rule30.PentaSpliceBellSimulation") |
| [A four-bit sender reads an unbounded run at every tick](splice_chime/README.md) | [penta_splice_chime.py](splice_chime/penta_splice_chime.py) | — |
| [A generated command at every step forever](splice_cycle/README.md) | [penta_splice_cycle.py](splice_cycle/penta_splice_cycle.py) | [1 of 6](../../Rule30/PentaSpliceContinuous.lean "Rule30.PentaSpliceContinuous") |
| [Five cells steer and report](splice_glint/README.md) | [penta_splice_glint.py](splice_glint/penta_splice_glint.py) | — |
| [Stationary detection and retry for a repeating four-bit signal](splice_signal/README.md) | [penta_splice_signal.py](splice_signal/penta_splice_signal.py) | [1 of 7](../../Rule30/PentaSpliceSignalCode.lean "Rule30.PentaSpliceSignalCode") |
| [A generated head switches the later command schedule](switch/README.md) | [penta_switch.py](switch/penta_switch.py) | [1 of 7](../../Rule30/PentaSwitchAlarm.lean "Rule30.PentaSwitchAlarm") |
| [A data-independent reporting clock on the five-phase queue](tempo/README.md) | [penta_tempo.py](tempo/penta_tempo.py) | [1 of 12](../../Rule30/PentaTempoBuild.lean "Rule30.PentaTempoBuild") |
| [A universal five-phase machine with external positive delays](tern/README.md) | [penta_tern.py](tern/penta_tern.py) | [1 of 8](../../Rule30/PentaTernSource.lean "Rule30.PentaTernSource") |
| [One infinite orbit, and a test for real feedback](tern_isolation/README.md) | [penta_tern_isolation.py](tern_isolation/penta_tern_isolation.py) | [1 of 7](../../Rule30/PentaTernInfinite.lean "Rule30.PentaTernInfinite") |
| [An ordinary orbit for any prescribed finite number of steps](tern_window/README.md) | [penta_tern_window.py](tern_window/penta_tern_window.py) | [1 of 6](../../Rule30/PentaTernDelay.lean "Rule30.PentaTernDelay") |
| [A universal source with one XOR register and three children](triad/README.md) | [penta_triad.py](triad/penta_triad.py) | [1 of 6](../../Rule30/PentaTriadSource.lean "Rule30.PentaTriadSource") |
| [A choice of two arbitrary programs using one bit](trigger/README.md) | [penta_trigger.py](trigger/penta_trigger.py) | [1 of 5](../../Rule30/PentaTriggerControl.lean "Rule30.PentaTriggerControl") |
| [A common schedule of repeated halt reports](twin/README.md) | [penta_twin.py](twin/penta_twin.py) | [1 of 10](../../Rule30/PentaTwin.lean "Rule30.PentaTwin") |
| [Two raw commands control one physical launch](twist/README.md) | [penta_twist.py](twist/penta_twist.py) | [1 of 13](../../Rule30/PentaTwistSignal.lean "Rule30.PentaTwistSignal") |
| [One external clock for the five-rule queue](veil/README.md) | [penta_veil.py](veil/penta_veil.py) | [1 of 10](../../Rule30/PentaVeilUniversal.lean "Rule30.PentaVeilUniversal") |
| [Five rules, two moving taps](visits/README.md) | [penta_visits.py](visits/penta_visits.py) | [1 of 7](../../Rule30/PentaFive.lean "Rule30.PentaFive") |
