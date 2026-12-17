# Write-once control and repeated circuit updates

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Write-once control on the original queue pulses](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find FORWARD_LOOM
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [A cyclic tag test with alternating ties](alternating/README.md) | [forward_loom_alternating.py](alternating/forward_loom_alternating.py) | [1 of 5](../../Rule30/ForwardLoomAlternating.lean "Rule30.ForwardLoomAlternating") |
| [Fixed preparation time for every input of the same length](anchor/README.md) | — | [Open](../../Rule30/ForwardLoomAnchorResult.lean "Rule30.ForwardLoomAnchorResult") |
| [A whole finite Rule 110 interval on one row](atlas/README.md) | [forward_loom_atlas.py](atlas/forward_loom_atlas.py) | — |
| [A physical branch for the eight-rule queue](b67_parity/README.md) | [forward_loom_b67_parity.py](b67_parity/forward_loom_b67_parity.py) | [1 of 11](../../Rule30/ForwardLoomB67ParityReach.lean "Rule30.ForwardLoomB67ParityReach") |
| [A stationary three-high receiver with a one-column input](b75_diagonal/README.md) | [forward_loom_b75_diagonal.py](b75_diagonal/forward_loom_b75_diagonal.py) | [1 of 9](../../Rule30/ForwardLoomB75DiagonalSlot.lean "Rule30.ForwardLoomB75DiagonalSlot") |
| [One shared input pin at site 34](b75_diagonal_station/README.md) | [forward_loom_b75_diagonal_station.py](b75_diagonal_station/forward_loom_b75_diagonal_station.py) | [1 of 6](../../Rule30/ForwardLoomB75DiagonalSeed.lean "Rule30.ForwardLoomB75DiagonalSeed") |
| [One relayed bit reaches any active state on a diagonal](b75_harbor/README.md) | [forward_loom_b75_harbor.py](b75_harbor/forward_loom_b75_harbor.py) | [1 of 4](../../Rule30/ForwardLoomB75HarborRelay.lean "Rule30.ForwardLoomB75HarborRelay") |
| [A stationary one-cell timer for the eight-rule queue](b75_meter/README.md) | [forward_loom_b75_meter.py](b75_meter/forward_loom_b75_meter.py) | [1 of 8](../../Rule30/ForwardLoomB75MeterTrack.lean "Rule30.ForwardLoomB75MeterTrack") |
| [A continuously listening three-pulse receiver](b75_pulse/README.md) | [forward_loom_b75_pulse.py](b75_pulse/forward_loom_b75_pulse.py) | [1 of 6](../../Rule30/ForwardLoomB75PulseThree.lean "Rule30.ForwardLoomB75PulseThree") |
| [A stationary Rule 30 listener for four high pulses](b75_quartet/README.md) | [forward_loom_b75_quartet.py](b75_quartet/forward_loom_b75_quartet.py) | [1 of 10](../../Rule30/ForwardLoomB75QuartetTrack.lean "Rule30.ForwardLoomB75QuartetTrack") |
| [A stationary all-tick alarm for an accepted timing gap](b75_strike/README.md) | [forward_loom_b75_strike.py](b75_strike/forward_loom_b75_strike.py) | [1 of 11](../../Rule30/ForwardLoomB75StrikeAlarm.lean "Rule30.ForwardLoomB75StrikeAlarm") |
| [A physical pulse compares for inequality](balance/README.md) | [forward_loom_balance.py](balance/forward_loom_balance.py) | [Open](../../Rule30/ForwardLoomBalanceCompare.lean "Rule30.ForwardLoomBalanceCompare") |
| [What can still trigger the signal after a write?](barrier/README.md) | [forward_loom_barrier.py](barrier/forward_loom_barrier.py) | [Open](../../Rule30/ForwardLoomBarrierReader.lean "Rule30.ForwardLoomBarrierReader") |
| [A stream of queue tasks drives a 13-tick clock](beacon/README.md) | [forward_loom_beacon.py](beacon/forward_loom_beacon.py) | [Open](../../Rule30/ForwardLoomBeaconResult.lean "Rule30.ForwardLoomBeaconResult") |
| [A delayed stream between fixed sites](beam/README.md) | [forward_loom_beam.py](beam/forward_loom_beam.py) | [1 of 11](../../Rule30/ForwardLoomBeamDelay.lean "Rule30.ForwardLoomBeamDelay") |
| [Two stationary reads write west and return](bend/README.md) | [forward_loom_bend.py](bend/forward_loom_bend.py) | [1 of 8](../../Rule30/ForwardLoomBendCode.lean "Rule30.ForwardLoomBendCode") |
| [A moving transition distinguishes marked heads](blink/README.md) | [forward_loom_blink.py](blink/forward_loom_blink.py) | [Open](../../Rule30/ForwardLoomBlinkSimulation.lean "Rule30.ForwardLoomBlinkSimulation") |
| [Multiple records on one pulse](books/README.md) | [forward_loom_books.py](books/forward_loom_books.py) | [Open](../../Rule30/ForwardLoomBooksHistory.lean "Rule30.ForwardLoomBooksHistory") |
| [One oscillator installation, exponentially many break dates](cadence/README.md) | — | [Open](../../Rule30/ForwardLoomCadenceSimulation.lean "Rule30.ForwardLoomCadenceSimulation") |
| [A six-bit signal when a growing queue first appends 11](capsule/README.md) | [forward_loom_capsule.py](capsule/forward_loom_capsule.py) | [Open](../../Rule30/ForwardLoomCapsuleResult.lean "Rule30.ForwardLoomCapsuleResult") |
| [Three generated Rule 110 values feed the next update](carousel/README.md) | [forward_loom_carousel.py](carousel/forward_loom_carousel.py) | [1 of 7](../../Rule30/ForwardLoomCarouselRun.lean "Rule30.ForwardLoomCarouselRun") |
| [One Boolean reading per tick, even after a late start](chorus/README.md) | [forward_loom_chorus.py](chorus/forward_loom_chorus.py) | [1 of 6](../../Rule30/ForwardLoomChorusResult.lean "Rule30.ForwardLoomChorusResult") |
| [The observation that survives a failed alarm](contrast/README.md) | [forward_loom_contrast.py](contrast/forward_loom_contrast.py) | [Open](../../Rule30/ForwardLoomPhaseContrast.lean "Rule30.ForwardLoomPhaseContrast") |
| [A uniform cable timed to a generated mark](corridor/README.md) | [forward_loom_corridor.py](corridor/forward_loom_corridor.py) | [Open](../../Rule30/ForwardLoomClock.lean "Rule30.ForwardLoomClock") |
| [A recurrent bit at a stationary writer](cycle/README.md) | [forward_loom_cycle.py](cycle/forward_loom_cycle.py) | [1 of 7](../../Rule30/ForwardLoomCycleFrame.lean "Rule30.ForwardLoomCycleFrame") |
| [A stationary 0001 writer that runs forever](cycle_live/README.md) | [forward_loom_cycle_live.py](cycle_live/forward_loom_cycle_live.py) | [1 of 6](../../Rule30/ForwardLoomCycleLivePeriod.lean "Rule30.ForwardLoomCycleLivePeriod") |
| [A first mark after arbitrarily many generated passes](depth/README.md) | [forward_loom_depth.py](depth/forward_loom_depth.py) | [Open](../../Rule30/ForwardLoomDepthHistory.lean "Rule30.ForwardLoomDepthHistory") |
| [One rate for many inputs and generated-write diagnostics](dial/README.md) | [forward_loom_dial.py](dial/forward_loom_dial.py) | [Open](../../Rule30/ForwardLoomDialSimulation.lean "Rule30.ForwardLoomDialSimulation") |
| [A stationary alarm from the length of a generated queue](drum/README.md) | [forward_loom_drum.py](drum/forward_loom_drum.py) | [Open](../../Rule30/ForwardLoomDrumResult.lean "Rule30.ForwardLoomDrumResult") |
| [One changed cell reverses every remaining test](drum_relay/README.md) | — | [Open](../../Rule30/ForwardLoomDrumRetime.lean "Rule30.ForwardLoomDrumRetime") |
| [A generated queue bit settles a tie](duel/README.md) | [forward_loom_duel.py](duel/forward_loom_duel.py) | — |
| [Resume listening after the empty tape alarm](echo/README.md) | — | [Open](../../Rule30/ForwardLoomEchoVeto.lean "Rule30.ForwardLoomEchoVeto") |
| [Empty-tape halting on every input of the four-slot pair program](empty/README.md) | [forward_loom_empty.py](empty/forward_loom_empty.py) | [Open](../../Rule30/ForwardLoomEmptySignal.lean "Rule30.ForwardLoomEmptySignal") |
| [A queue launch controls two independent counts](escort/README.md) | [forward_loom_escort.py](escort/forward_loom_escort.py) | — |
| [A generated queue bit drives a moving register](feed/README.md) | [forward_loom_feed.py](feed/forward_loom_feed.py) | [Open](../../Rule30/ForwardLoomFeedTrial.lean "Rule30.ForwardLoomFeedTrial") |
| [One stationary oscillator with fixed pair wiring](fold/README.md) | — | [Open](../../Rule30/ForwardLoomFoldSimulation.lean "Rule30.ForwardLoomFoldSimulation") |
| [A sender writes a packet queue during the first pass](forge/README.md) | [forward_loom_forge.py](forge/forward_loom_forge.py) | [Open](../../Rule30/ForwardLoomForgeResult.lean "Rule30.ForwardLoomForgeResult") |
| [Passing a generated pair to another writer](forge_drive/README.md) | [forward_loom_forge_drive.py](forge_drive/forward_loom_forge_drive.py) | [Open](../../Rule30/ForwardLoomForgeDriveResult.lean "Rule30.ForwardLoomForgeDriveResult") |
| [The first 11 in a cyclic tape reaches a stationary clock](funnel/README.md) | [forward_loom_funnel.py](funnel/forward_loom_funnel.py) | [Open](../../Rule30/ForwardLoomFunnelResult.lean "Rule30.ForwardLoomFunnelResult") |
| [Two literal moving cells at every queue command](glass/README.md) | [forward_loom_glass.py](glass/forward_loom_glass.py) | [Open](../../Rule30/ForwardLoomGlassPhysical.lean "Rule30.ForwardLoomGlassPhysical") |
| [A stationary oscillator for a full grid of tag inputs](grid/README.md) | — | [Open](../../Rule30/ForwardLoomGridSimulation.lean "Rule30.ForwardLoomGridSimulation") |
| [Third-sweep issue at a fixed head](harvest/README.md) | [forward_loom_harvest.py](harvest/forward_loom_harvest.py) | [1 of 7](../../Rule30/ForwardLoomHarvestSource.lean "Rule30.ForwardLoomHarvestSource") |
| [A unique queue simulation for a family of two-input programs](history/README.md) | [forward_loom_history.py](history/forward_loom_history.py) | [Open](../../Rule30/ForwardLoomHistoryStrip.lean "Rule30.ForwardLoomHistoryStrip") |
| [A returning bit becomes a queue item](intake/README.md) | [forward_loom_intake.py](intake/forward_loom_intake.py) | [1 of 6](../../Rule30/ForwardLoomBendIntake.lean "Rule30.ForwardLoomBendIntake") |
| [A physical gate chain for a three-entry marked language](latch/README.md) | [forward_loom_latch.py](latch/forward_loom_latch.py) | [1 of 8](../../Rule30/ForwardLoomLatch.lean "Rule30.ForwardLoomLatch") |
| [A generated local mark reaches the stationary receiver](lens/README.md) | [forward_loom_lens.py](lens/forward_loom_lens.py) | [Open](../../Rule30/ForwardLoomLensReference.lean "Rule30.ForwardLoomLensReference") |
| [Arbitrarily many full passes before the multiple-record contact](lift/README.md) | [forward_loom_lift.py](lift/forward_loom_lift.py) | [Open](../../Rule30/ForwardLoomLiftLanguage.lean "Rule30.ForwardLoomLiftLanguage") |
| [A nonregular head bit at a common command](median/README.md) | — | [Open](../../Rule30/ForwardLoomMedianResult.lean "Rule30.ForwardLoomMedianResult") |
| [The generated head changes a later memory cell](memory/README.md) | [forward_loom_memory.py](memory/forward_loom_memory.py) | [1 of 7](../../Rule30/ForwardLoomMemory.lean "Rule30.ForwardLoomMemory") |
| [A finite encoding for every input of a 14-rule program](mirror/README.md) | — | — |
| [Eight live inputs in one packet](octet/README.md) | [forward_loom_octet.py](octet/forward_loom_octet.py) | [1 of 6](../../Rule30/ForwardLoomOctetPeriod.lean "Rule30.ForwardLoomOctetPeriod") |
| [A NAND gate reads the oldest of eight bits](octet_gates/README.md) | [forward_loom_octet_gates.py](octet_gates/forward_loom_octet_gates.py) | [1 of 2](../../Rule30/ForwardLoomOctetNand.lean "Rule30.ForwardLoomOctetNand") |
| [Independent operands and a length-only sampling time](offset/README.md) | [forward_loom_offset.py](offset/forward_loom_offset.py) | [Open](../../Rule30/ForwardLoomOffsetHistory.lean "Rule30.ForwardLoomOffsetHistory") |
| [Two independent sets of sites control a single clock](orchard/README.md) | — | [Open](../../Rule30/ForwardLoomOrchardResult.lean "Rule30.ForwardLoomOrchardResult") |
| [Write-once control on the original queue pulses](overview/README.md) | [forward_loom.py](overview/forward_loom.py) | [1 of 9](../../Rule30/ForwardLoom.lean "Rule30.ForwardLoom") |
| [An all-input marked cyclic tag program with parity memory](pair/README.md) | [forward_loom_pair.py](pair/forward_loom_pair.py) | [Open](../../Rule30/ForwardLoomPairSignal.lean "Rule30.ForwardLoomPairSignal") |
| [A changed write reaches the next sweep](parcel/README.md) | [forward_loom_parcel.py](parcel/forward_loom_parcel.py) | [1 of 9](../../Rule30/ForwardLoomParcelCode.lean "Rule30.ForwardLoomParcelCode") |
| [A fixed-period queue launch and a rejected generated one](phase/README.md) | [forward_loom_phase.py](phase/forward_loom_phase.py) | [Open](../../Rule30/ForwardLoomPhaseInterval.lean "Rule30.ForwardLoomPhaseInterval") |
| [The stationary clock compares two unbounded operands](pivot/README.md) | — | [Open](../../Rule30/ForwardLoomPivotSimulation.lean "Rule30.ForwardLoomPivotSimulation") |
| [Comparing positions of the first generated five-rule bits](plait/README.md) | [forward_loom_plait.py](plait/forward_loom_plait.py) | [Open](../../Rule30/ForwardLoomPlaitIssue.lean "Rule30.ForwardLoomPlaitIssue") |
| [One column on four complete tag runs](pocket/README.md) | [forward_loom_pocket.py](pocket/forward_loom_pocket.py) | [1 of 6](../../Rule30/ForwardLoomPocketWatch.lean "Rule30.ForwardLoomPocketWatch") |
| [The selected write stays live through an unbounded queue](posting/README.md) | [forward_loom_posting.py](posting/forward_loom_posting.py) | [Open](../../Rule30/ForwardLoomPostingFlight.lean "Rule30.ForwardLoomPostingFlight") |
| [Returning a distinction to a fixed site](probe/README.md) | [forward_loom_probe.py](probe/forward_loom_probe.py) | [1 of 2](../../Rule30/ForwardLoomProbeBit.lean "Rule30.ForwardLoomProbeBit") |
| [An alarm with no clock or stored samples](quartet/README.md) | — | [Open](../../Rule30/ForwardLoomQuartetResult.lean "Rule30.ForwardLoomQuartetResult") |
| [First marked head as the sole trigger on a nonregular promise](ratio/README.md) | [forward_loom_ratio.py](ratio/forward_loom_ratio.py) | [Open](../../Rule30/ForwardLoomRatioCut.lean "Rule30.ForwardLoomRatioCut") |
| [A sharp terminal window for queue histories](reader/README.md) | [forward_loom_reader.py](reader/forward_loom_reader.py) | [Open](../../Rule30/ForwardLoomHistoryMinimum.lean "Rule30.ForwardLoomHistoryMinimum") |
| [A physical return from site 85](recall/README.md) | [forward_loom_recall.py](recall/forward_loom_recall.py) | [Open](../../Rule30/ForwardLoomRecallCase.lean "Rule30.ForwardLoomRecallCase") |
| [A generated queue launch and a physical record comparison](record/README.md) | [forward_loom_record.py](record/forward_loom_record.py) | [Open](../../Rule30/ForwardLoomRecordWeights.lean "Rule30.ForwardLoomRecordWeights") |
| [A fixed-head queue of preloaded records](reel/README.md) | [forward_loom_reel.py](reel/forward_loom_reel.py) | [Open](../../Rule30/ForwardLoomReelResult.lean "Rule30.ForwardLoomReelResult") |
| [A two-cell register on the clock channel](register/README.md) | [forward_loom_register.py](register/forward_loom_register.py) | [1 of 6](../../Rule30/ForwardLoomRegisterMask.lean "Rule30.ForwardLoomRegisterMask") |
| [Return from storage to an active writer](rejoin/README.md) | [forward_loom_rejoin.py](rejoin/forward_loom_rejoin.py) | [Open](../../Rule30/ForwardLoomRejoinExample.lean "Rule30.ForwardLoomRejoinExample") |
| [A stationary 0011 detector for every finite binary tape](relay_all/README.md) | [forward_loom_relay_all.py](relay_all/forward_loom_relay_all.py) | [Open](../../Rule30/ForwardLoomRelayAllRead.lean "Rule30.ForwardLoomRelayAllRead") |
| [A generated input to a relay on every tape](relay_probe/README.md) | [forward_loom_relay_probe.py](relay_probe/forward_loom_relay_probe.py) | — |
| [An empty queue resets a reusable clock](retry/README.md) | [forward_loom_retry.py](retry/forward_loom_retry.py) | — |
| [Two exact carrier rays rule out higher queue taps](rigidity/README.md) | [forward_loom_rigidity.py](rigidity/forward_loom_rigidity.py) | [1 of 2](../../Rule30/ForwardLoomRigidityEast.lean "Rule30.ForwardLoomRigidityEast") |
| [Chaining arbitrarily many five-rule reductions](runnel/README.md) | [forward_loom_runnel.py](runnel/forward_loom_runnel.py) | [Open](../../Rule30/ForwardLoomRunnelHeartbeat.lean "Rule30.ForwardLoomRunnelHeartbeat") |
| [One site chooses the direction of a stationary count comparison](scale/README.md) | [forward_loom_scale.py](scale/forward_loom_scale.py) | [Open](../../Rule30/ForwardLoomScaleLayout.lean "Rule30.ForwardLoomScaleLayout") |
| [A generated signal breaks a clock at one fixed site](seam/README.md) | [forward_loom_seam.py](seam/forward_loom_seam.py) | [1 of 2](../../Rule30/WatchMachine.lean "Rule30.WatchMachine") |
| [Reading the entire queue from a single row](seam_reader/README.md) | [forward_loom_seam_reader.py](seam_reader/forward_loom_seam_reader.py) | [Open](../../Rule30/ForwardLoomSeamScope.lean "Rule30.ForwardLoomSeamScope") |
| [When an unchanged clock strip rules out a stationary writer](seam_strip/README.md) | — | [Open](../../Rule30/ForwardLoomSeamCycling.lean "Rule30.ForwardLoomSeamCycling") |
| [An unmarked generated command controls both alarm outcomes](select/README.md) | [forward_loom_select.py](select/forward_loom_select.py) | [Open](../../Rule30/ForwardLoomSelectDiagnostic.lean "Rule30.ForwardLoomSelectDiagnostic") |
| [A single period-101 background for finite stationary programs](selvedge/README.md) | [forward_loom_selvedge.py](selvedge/forward_loom_selvedge.py) | [1 of 9](../../Rule30/ForwardLoomSelvedgeSource.lean "Rule30.ForwardLoomSelvedgeSource") |
| [Two physical counters guard a generated mark](shutter/README.md) | [forward_loom_shutter.py](shutter/forward_loom_shutter.py) | [1 of 7](../../Rule30/ForwardLoomLift.lean "Rule30.ForwardLoomLift") |
| [A stationary alarm for a 24-rule cyclic tag program](sieve/README.md) | — | [Open](../../Rule30/ForwardLoomSieveResult.lean "Rule30.ForwardLoomSieveResult") |
| [A stationary closed Rule 110 feedback loop](skein/README.md) | [forward_loom_skein.py](skein/forward_loom_skein.py) | [1 of 10](../../Rule30/ForwardLoomSkeinRun.lean "Rule30.ForwardLoomSkeinRun") |
| [A stationary oscillator for true empty tape](spark/README.md) | [forward_loom_spark.py](spark/forward_loom_spark.py) | [Open](../../Rule30/ForwardLoomSparkSimulation.lean "Rule30.ForwardLoomSparkSimulation") |
| [When a vertical clock means the tag program is still running](spark_short/README.md) | — | [1 of 5](../../Rule30/ForwardLoomSparkShortBeat.lean "Rule30.ForwardLoomSparkShortBeat") |
| [Three stored records detect NAND in the five-rule system](spindle/README.md) | [forward_loom_spindle.py](spindle/forward_loom_spindle.py) | [Open](../../Rule30/ForwardLoomSpindleVeto.lean "Rule30.ForwardLoomSpindleVeto") |
| [One five-rule halt test feeds another](spindle_circuit/README.md) | [forward_loom_spindle_circuit.py](spindle_circuit/forward_loom_spindle_circuit.py) | [Open](../../Rule30/ForwardLoomSpindleCircuitEdit.lean "Rule30.ForwardLoomSpindleCircuitEdit") |
| [One oscillator and a range of first exhaustion commands](spool/README.md) | — | [Open](../../Rule30/ForwardLoomSpoolSimulation.lean "Rule30.ForwardLoomSpoolSimulation") |
| [A nine-state alarm criterion on eight-rule commands](spur/README.md) | [forward_loom_spur.py](spur/forward_loom_spur.py) | [1 of 7](../../Rule30/ForwardLoomSpurCounter.lean "Rule30.ForwardLoomSpurCounter") |
| [The same contact tick for both program branches](stride/README.md) | [forward_loom_stride.py](stride/forward_loom_stride.py) | — |
| [A signal at the first marked launch](strike/README.md) | [forward_loom_strike.py](strike/forward_loom_strike.py) | [Open](../../Rule30/ForwardLoomStrikeApproach.lean "Rule30.ForwardLoomStrikeApproach") |
| [A moving three-state register](switch/README.md) | [forward_loom_switch.py](switch/forward_loom_switch.py) | — |
| [Two stored choices meet at a stationary writer](tandem/README.md) | [forward_loom_tandem.py](tandem/forward_loom_tandem.py) | [1 of 2](../../Rule30/ForwardLoomTandem.lean "Rule30.ForwardLoomTandem") |
| [A return that changes its carried bit](toggle/README.md) | [forward_loom_toggle.py](toggle/forward_loom_toggle.py) | [1 of 15](../../Rule30/ForwardLoomToggleMask.lean "Rule30.ForwardLoomToggleMask") |
| [One incoming path and one transfer time for a 24-rule program](toll/README.md) | — | [Open](../../Rule30/ForwardLoomTollResult.lean "Rule30.ForwardLoomTollResult") |
| [Two Rule 110 updates and a stationary alarm](treadle/README.md) | [forward_loom_treadle.py](treadle/forward_loom_treadle.py) | [1 of 8](../../Rule30/ForwardLoomTreadleSignal.lean "Rule30.ForwardLoomTreadleSignal") |
| [Three highs with only two stationary instructions](trio/README.md) | [forward_loom_trio.py](trio/forward_loom_trio.py) | [1 of 8](../../Rule30/ForwardLoomTrio.lean "Rule30.ForwardLoomTrio") |
| [A physical deadline on a recurring queue contact](valve/README.md) | [forward_loom_valve.py](valve/forward_loom_valve.py) | [1 of 9](../../Rule30/ForwardLoomValve.lean "Rule30.ForwardLoomValve") |
| [Counting matches against a changing Rule 30 bit](weave/README.md) | [forward_loom_weave.py](weave/forward_loom_weave.py) | [Open](../../Rule30/ForwardLoomWeaveResult.lean "Rule30.ForwardLoomWeaveResult") |
| [Three weights determine the read time of a two-input program](weights/README.md) | [forward_loom_weights.py](weights/forward_loom_weights.py) | — |
| [A fresh admission every turn at the same head](wheel/README.md) | [forward_loom_wheel.py](wheel/forward_loom_wheel.py) | [1 of 8](../../Rule30/ForwardLoomBendWheelQueue.lean "Rule30.ForwardLoomBendWheelQueue") |
| [Watch a child reread a newly admitted bit](wheel_run/README.md) | [forward_loom_wheel_run.py](wheel_run/forward_loom_wheel_run.py) | [Open](../../Rule30/ForwardLoomBendWheelAlarm.lean "Rule30.ForwardLoomBendWheelAlarm") |
| [One pair of periodic backgrounds for finite two-slot queue programs](wheel_stop/README.md) | [forward_loom_wheel_stop.py](wheel_stop/forward_loom_wheel_stop.py) | [1 of 6](../../Rule30/ForwardLoomBendWheelFilter.lean "Rule30.ForwardLoomBendWheelFilter") |
