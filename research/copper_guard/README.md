# Recognizing packet boundaries and checking signal range

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [A generated packet identifies its own boundaries](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find COPPER_GUARD
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Thirteen consecutive literal misses are optimal](aperture/README.md) | [copper_guard_aperture.py](aperture/copper_guard_aperture.py) | [1 of 6](../../Rule30/CopperGuardAperture.lean "Rule30.CopperGuardAperture") |
| [Calculating an address in the eight-rule cyclic tag system](atlas/README.md) | [copper_guard_atlas.py](atlas/copper_guard_atlas.py) | [1 of 4](../../Rule30/CopperGuardAtlasTable.lean "Rule30.CopperGuardAtlasTable") |
| [A shared physical read for every address of a finite table](bank/README.md) | [copper_guard_bank.py](bank/copper_guard_bank.py) | [1 of 13](../../Rule30/CopperGuardBankResult.lean "Rule30.CopperGuardBankResult") |
| [One station for many halt signal delays](batch/README.md) | [copper_guard_batch.py](batch/copper_guard_batch.py) | [1 of 2](../../Rule30/CopperGuardBatch.lean "Rule30.CopperGuardBatch") |
| [A fixed halt word in the moving head sequence](beacon/README.md) | [copper_guard_beacon.py](beacon/copper_guard_beacon.py) | [1 of 3](../../Rule30/CopperGuardBeacon.lean "Rule30.CopperGuardBeacon") |
| [A five-rule alarm after two generations of writes](bobbin/README.md) | [copper_guard_bobbin.py](bobbin/copper_guard_bobbin.py) | [1 of 2](../../Rule30/CompassQueueMaskLine.lean "Rule30.CompassQueueMaskLine") |
| [A clock contact between generated writes](boundary/README.md) | — | [1 of 7](../../Rule30/CopperGuardBoundaryPhysical.lean "Rule30.CopperGuardBoundaryPhysical") |
| [A one-cell flag carrier with a stationary receiver](carrier/README.md) | [copper_guard_carrier.py](carrier/copper_guard_carrier.py) | [1 of 7](../../Rule30/CopperGuardCarrier.lean "Rule30.CopperGuardCarrier") |
| [A stationary comparator for an eight-rule program](chime/README.md) | [copper_guard_chime.py](chime/copper_guard_chime.py) | [1 of 13](../../Rule30/CopperGuardChimeResult.lean "Rule30.CopperGuardChimeResult") |
| [Recovering a periodic relay background over seventeen ticks](compact/README.md) | [copper_guard_compact.py](compact/copper_guard_compact.py) | [Open](../../Rule30/CopperGuardCompactSize.lean "Rule30.CopperGuardCompactSize") |
| [How far must the eight-rule signal travel?](cone/README.md) | — | [1 of 9](../../Rule30/CompassQueueBinaryDrift.lean "Rule30.CompassQueueBinaryDrift") |
| [Where earlier copies of a halt signal stop](drop/README.md) | [copper_guard_drop.py](drop/copper_guard_drop.py) | [1 of 14](../../Rule30/WatchHeadCanalFrontierLimit.lean "Rule30.WatchHeadCanalFrontierLimit") |
| [A four-state controller on a generated queue contact](duet/README.md) | [copper_guard_duet.py](duet/copper_guard_duet.py) | [Open](../../Rule30/CopperGuardDuetSimulation.lean "Rule30.CopperGuardDuetSimulation") |
| [Why an eastern receiver needs a distance bound](far/README.md) | — | [1 of 5](../../Rule30/CopperGuardFarContact.lean "Rule30.CopperGuardFarContact") |
| [A generated OR reaches two fixed alarm cells](field/README.md) | [copper_guard_field.py](field/copper_guard_field.py) | [Open](../../Rule30/CopperGuardFieldResult.lean "Rule30.CopperGuardFieldResult") |
| [A generated bit can dispatch an arbitrary cyclic tag program](fork/README.md) | [copper_guard_fork.py](fork/copper_guard_fork.py) | [1 of 14](../../Rule30/CopperGuardForkBlock.lean "Rule30.CopperGuardForkBlock") |
| [Forward-only launch tracking](forward/README.md) | — | [1 of 12](../../Rule30/CopperGuardForward.lean "Rule30.CopperGuardForward") |
| [A moving controller changes a fixed alarm](harbor/README.md) | [copper_guard_harbor.py](harbor/copper_guard_harbor.py) | [1 of 10](../../Rule30/QuickDecade.lean "Rule30.QuickDecade") |
| [One register and eight operations with a conditional stop](harbor_bay/README.md) | [copper_guard_harbor_bay.py](harbor_bay/copper_guard_harbor_bay.py) | [1 of 12](../../Rule30/CopperGuardHarborSeal.lean "Rule30.CopperGuardHarborSeal") |
| [Returning six-bit gate with a single exit word](harbor_port/README.md) | [copper_guard_harbor_port.py](harbor_port/copper_guard_harbor_port.py) | [1 of 12](../../Rule30/CopperGuardHarborPort.lean "Rule30.CopperGuardHarborPort") |
| [A generated moving bit controls both outcomes](harbor_twin/README.md) | [copper_guard_harbor_twin.py](harbor_twin/copper_guard_harbor_twin.py) | [1 of 3](../../Rule30/CopperGuardHarborTwinProgram.lean "Rule30.CopperGuardHarborTwinProgram") |
| [Two stationary cells for a returning control](knock/README.md) | [copper_guard_knock.py](knock/copper_guard_knock.py) | [1 of 9](../../Rule30/CopperGuardBurst.lean "Rule30.CopperGuardBurst") |
| [Conditions for a receiver to wait indefinitely](lattice/README.md) | [copper_guard_lattice.py](lattice/copper_guard_lattice.py) | [1 of 11](../../Rule30/CopperGuardLatticeGap.lean "Rule30.CopperGuardLatticeGap") |
| [One edit during a generated write vetoes the verdict forever](lock/README.md) | — | [1 of 6](../../Rule30/CopperGuardLockLatch.lean "Rule30.CopperGuardLockLatch") |
| [An exact alarm after an unbounded number of writes](march/README.md) | [copper_guard_march.py](march/copper_guard_march.py) | [1 of 10](../../Rule30/CopperGuardMarch.lean "Rule30.CopperGuardMarch") |
| [Two generated queue heads meet at the same tick](meet/README.md) | [copper_guard_meet.py](meet/copper_guard_meet.py) | [1 of 7](../../Rule30/CopperGuardMeetBoard.lean "Rule30.CopperGuardMeetBoard") |
| [A sharp limit on simultaneous generated commands](meet_limit/README.md) | — | [1 of 3](../../Rule30/CopperGuardMeetRank.lean "Rule30.CopperGuardMeetRank") |
| [Counting westbound clearances](meter/README.md) | — | [1 of 9](../../Rule30/CopperGuardStrip.lean "Rule30.CopperGuardStrip") |
| [Two consecutive zeros at a fixed site](octave/README.md) | [copper_guard_octave.py](octave/copper_guard_octave.py) | [1 of 13](../../Rule30/CopperGuardOctaveLayout.lean "Rule30.CopperGuardOctaveLayout") |
| [A generated packet identifies its own boundaries](overview/README.md) | [copper_guard.py](overview/copper_guard.py) | [1 of 8](../../Rule30/CopperGuardWindow.lean "Rule30.CopperGuardWindow") |
| [Letting the detector know every hold](pause/README.md) | [copper_guard_pause.py](pause/copper_guard_pause.py) | [1 of 9](../../Rule30/CopperGuardPauseFixed.lean "Rule30.CopperGuardPauseFixed") |
| [A genuine generated head carries the first alarm](pier/README.md) | — | [1 of 10](../../Rule30/CopperGuardPierResult.lean "Rule30.CopperGuardPierResult") |
| [A unique point in space and time for a detector pattern](pin/README.md) | — | [1 of 7](../../Rule30/CopperGuardPinChorus.lean "Rule30.CopperGuardPinChorus") |
| [Why a recurring receiver needs an aperiodic western background](post/README.md) | — | [1 of 7](../../Rule30/CopperGuardPostResult.lean "Rule30.CopperGuardPostResult") |
| [A four-bit sender during generated commands](prompt/README.md) | — | [1 of 6](../../Rule30/CopperGuardPrompt.lean "Rule30.CopperGuardPrompt") |
| [What a moving reader can learn from a geometric schedule](rail/README.md) | — | [1 of 7](../../Rule30/CopperGuardRail.lean "Rule30.CopperGuardRail") |
| [A positive test that resets the gate after a miss](reed/README.md) | [copper_guard_reed.py](reed/copper_guard_reed.py) | [1 of 10](../../Rule30/CopperGuardReed.lean "Rule30.CopperGuardReed") |
| [Two generated symbols and a cancel pulse](reel/README.md) | [copper_guard_reel.py](reel/copper_guard_reel.py) | [1 of 11](../../Rule30/CopperGuardReelResult.lean "Rule30.CopperGuardReelResult") |
| [A later copy of a generated flag reaches a fixed station](retry/README.md) | [copper_guard_retry.py](retry/copper_guard_retry.py) | [1 of 11](../../Rule30/CompassQueueBinary.lean "Rule30.CompassQueueBinary") |
| [A moving gate that ignores a variable upper field](screen/README.md) | — | [Open](../../Rule30/CopperGuardScreenRail.lean "Rule30.CopperGuardScreenRail") |
| [Guarded empty contacts](sentinel/README.md) | [copper_guard_sentinel.py](sentinel/copper_guard_sentinel.py) | [1 of 4](../../Rule30/CopperGuardSentinel.lean "Rule30.CopperGuardSentinel") |
| [How deep must a moving detector look?](sentinel_depth/README.md) | [copper_guard_sentinel_depth.py](sentinel_depth/copper_guard_sentinel_depth.py) | [1 of 2](../../Rule30/CopperGuardSentinel.lean "Rule30.CopperGuardSentinel") |
| [Can a generated head drive the four-bit sender’s alarm?](shadow/README.md) | — | [1 of 6](../../Rule30/CopperGuardShadow.lean "Rule30.CopperGuardShadow") |
| [Exact delay for a signal arriving from the east](sharp/README.md) | [copper_guard_sharp.py](sharp/copper_guard_sharp.py) | [1 of 7](../../Rule30/CouplerWicket.lean "Rule30.CouplerWicket") |
| [A six-tick return at one physical cell](single/README.md) | [copper_guard_single.py](single/copper_guard_single.py) | [1 of 5](../../Rule30/CopperGuardWord.lean "Rule30.CopperGuardWord") |
| [Locating a gate from two eastern sites](stamp/README.md) | [copper_guard_stamp.py](stamp/copper_guard_stamp.py) | [1 of 5](../../Rule30/CopperGuardStampMark.lean "Rule30.CopperGuardStampMark") |
| [When finite memory cannot authenticate a moving clock](suffix/README.md) | — | [1 of 16](../../Rule30/CopperGuardSuffixTrack.lean "Rule30.CopperGuardSuffixTrack") |
| [A protective bit after arbitrarily many halt flag writes](thread/README.md) | [copper_guard_thread.py](thread/copper_guard_thread.py) | [Open](../../Rule30/CopperGuardThreadResult.lean "Rule30.CopperGuardThreadResult") |
| [Two raw reads to advance the moving queue](timer/README.md) | [copper_guard_timer.py](timer/copper_guard_timer.py) | [1 of 2](../../Rule30/CopperGuardTimer.lean "Rule30.CopperGuardTimer") |
| [An eight-rule alarm selected by word length](track/README.md) | [copper_guard_track.py](track/copper_guard_track.py) | [1 of 5](../../Rule30/CopperGuardTrackAlarm.lean "Rule30.CopperGuardTrackAlarm") |
| [One capture time for a generated OR](two/README.md) | [copper_guard_two.py](two/copper_guard_two.py) | [1 of 7](../../Rule30/CopperGuardTwoPlan.lean "Rule30.CopperGuardTwoPlan") |
| [The same receiver with a westbound input](west/README.md) | [copper_guard_carrier_west.py](west/copper_guard_carrier_west.py) | [1 of 3](../../Rule30/CopperGuardCarrierGap.lean "Rule30.CopperGuardCarrierGap") |
