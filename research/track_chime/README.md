# Clock division and synchronization on the eight-rule queue

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Four high samples on an eight-rule queue clock](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find TRACK_CHIME
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Two physical outcomes in the eight-rule repeating halt example](answer/README.md) | [track_chime_answer.py](answer/track_chime_answer.py) | [1 of 6](../../Rule30/TrackChimeAnswerResult.lean "Rule30.TrackChimeAnswerResult") |
| [A stationary, repeating Rule 30 alarm for the four-high code](beat/README.md) | [track_chime_beat.py](beat/track_chime_beat.py) | [1 of 10](../../Rule30/TagRelayApexBridgeCompile.lean "Rule30.TagRelayApexBridgeCompile") |
| [When the second clock leaves the first clock's light cone](cone/README.md) | [track_chime_cone.py](cone/track_chime_cone.py) | [1 of 8](../../Rule30/CompassQueueBody.lean "Rule30.CompassQueueBody") |
| [A westbound bit at the triplet clock rate](courier/README.md) | [track_chime_courier.py](courier/track_chime_courier.py) | [1 of 8](../../Rule30/TrackChimeCourierLine.lean "Rule30.TrackChimeCourierLine") |
| [A westbound sample starts a recurring three-input receiver](courier_join/README.md) | [track_chime_courier_join.py](courier_join/track_chime_courier_join.py) | [1 of 6](../../Rule30/TrackChimeCourierJoin.lean "Rule30.TrackChimeCourierJoin") |
| [A delayed turn on the eight-rule input](crank/README.md) | [track_chime_crank.py](crank/track_chime_crank.py) | [1 of 9](../../Rule30/TrackChimeCrankTiming.lean "Rule30.TrackChimeCrankTiming") |
| [Two independent inputs steer a stationary halt prediction](crossbar/README.md) | [track_chime_crossbar.py](crossbar/track_chime_crossbar.py) | [1 of 8](../../Rule30/TrackChimeCrossbarPins.lean "Rule30.TrackChimeCrossbarPins") |
| [The eight-rule source and a stationary oscillator on one row](cycle/README.md) | — | [1 of 6](../../Rule30/TrackChimeCycleApex.lean "Rule30.TrackChimeCycleApex") |
| [Two clocks from a growing network of dividers](divider/README.md) | [track_chime_divider.py](divider/track_chime_divider.py) | [1 of 8](../../Rule30/TrackChimeDividerTrain.lean "Rule30.TrackChimeDividerTrain") |
| [Two delay channels can drive the moving reader](drum/README.md) | [track_chime_drum.py](drum/track_chime_drum.py) | [1 of 8](../../Rule30/TrackChimeDrumTick.lean "Rule30.TrackChimeDrumTick") |
| [A finite-state cellular observer for Rule 30](fabric/README.md) | — | [1 of 10](../../Rule30/TrackChimeFabricProduct.lean "Rule30.TrackChimeFabricProduct") |
| [Any subset of an unbounded array can signal site zero](fan_in/README.md) | [track_chime_fan_in.py](fan_in/track_chime_fan_in.py) | [1 of 7](../../Rule30/TrackChimeFanInAlarm.lean "Rule30.TrackChimeFanInAlarm") |
| [Every tick launches a westward flight](flights/README.md) | [track_chime_flights.py](flights/track_chime_flights.py) | [1 of 15](../../Rule30/TrackChimeFrostFlightPrefix.lean "Rule30.TrackChimeFrostFlightPrefix") |
| [The first raw one on a westbound scan](frost/README.md) | [track_chime_frost.py](frost/track_chime_frost.py) | [1 of 6](../../Rule30/TrackChimeFrostSeed.lean "Rule30.TrackChimeFrostSeed") |
| [A raw 11 packet breaks and the next one passes](frost_flight/README.md) | — | [1 of 6](../../Rule30/TrackChimeFrostFlightRaw.lean "Rule30.TrackChimeFrostFlightRaw") |
| [A nearest-neighbor circuit for the westward scan](frost_grid/README.md) | — | [1 of 4](../../Rule30/TrackChimeFrostGridRule.lean "Rule30.TrackChimeFrostGridRule") |
| [Load the input from ordinary binary sites](frost_pin/README.md) | — | [1 of 6](../../Rule30/TrackChimeFrostSeed.lean "Rule30.TrackChimeFrostSeed") |
| [A uniform startup from a binary patch](frost_strip/README.md) | — | [1 of 12](../../Rule30/TrackChimeFrostStripPadding.lean "Rule30.TrackChimeFrostStripPadding") |
| [Shared contact blocks for an unrestricted OR](fuse/README.md) | [track_chime_fuse.py](fuse/track_chime_fuse.py) | [1 of 9](../../Rule30/TrackChimeFuseSupport.lean "Rule30.TrackChimeFuseSupport") |
| [A stationary gate with five independent input labels](gate/README.md) | [track_chime_gate.py](gate/track_chime_gate.py) | [1 of 2](../../Rule30/TrackChimeGateCode.lean "Rule30.TrackChimeGateCode") |
| [Scheduling the same command contacts by raw returns](gauge/README.md) | [track_chime_gauge.py](gauge/track_chime_gauge.py) | [1 of 9](../../Rule30/TrackChimeFrostFlightGaugeResult.lean "Rule30.TrackChimeFrostFlightGaugeResult") |
| [A command and its clock on the same moving ray](gauge_flat/README.md) | [track_chime_gauge_flat.py](gauge_flat/track_chime_gauge_flat.py) | [1 of 6](../../Rule30/TrackChimeFrostFlightGaugeFlatResult.lean "Rule30.TrackChimeFrostFlightGaugeFlatResult") |
| [Read the two marks immediately](gauge_split/README.md) | — | [1 of 6](../../Rule30/TrackChimeFrostFlightGaugeSplitResult.lean "Rule30.TrackChimeFrostFlightGaugeSplitResult") |
| [A repeating halt receiver on the eight-rule input row](octet/README.md) | [track_chime_octet.py](octet/track_chime_octet.py) · [track_chime_octet_run.py](octet/track_chime_octet_run.py) | [1 of 9](../../Rule30/TrackChimeOctetLink.lean "Rule30.TrackChimeOctetLink") |
| [One pass over the westbound flights](online/README.md) | [track_chime_online.py](online/track_chime_online.py) | [1 of 7](../../Rule30/TrackChimeFrostFlightOnlineFront.lean "Rule30.TrackChimeFrostFlightOnlineFront") |
| [Four high samples on an eight-rule queue clock](overview/README.md) | [track_chime.py](overview/track_chime.py) | [1 of 7](../../Rule30/TrackChimeHalt.lean "Rule30.TrackChimeHalt") |
| [One bit per flight, with every latch initially clear](parity/README.md) | [track_chime_parity.py](parity/track_chime_parity.py) | [1 of 11](../../Rule30/TrackChimeFrostFlightParityLatch.lean "Rule30.TrackChimeFrostFlightParityLatch") |
| [Following a program by reading two cells per command](point/README.md) | [track_chime_point.py](point/track_chime_point.py) | [1 of 7](../../Rule30/TrackChimeFrostFlightPointTrace.lean "Rule30.TrackChimeFrostFlightPointTrace") |
| [Vertical clock interruptions from active commands](pulse/README.md) | — | [1 of 5](../../Rule30/TrackChimePulseClock.lean "Rule30.TrackChimePulseClock") |
| [One cell per input in the eight-rule repeating halt example](pulse137/README.md) | [track_chime_pulse137.py](pulse137/track_chime_pulse137.py) | [1 of 10](../../Rule30/TrackChimePulse137Support.lean "Rule30.TrackChimePulse137Support") |
| [Reading a command by comparing two lost beats](pulse_pair/README.md) | — | [1 of 7](../../Rule30/ForwardLoomSpurWalker.lean "Rule30.ForwardLoomSpurWalker") |
| [Any one of arbitrarily many contacts can ring the same station](rally/README.md) | [track_chime_rally.py](rally/track_chime_rally.py) | [1 of 7](../../Rule30/TrackChimeRallyProtocol.lean "Rule30.TrackChimeRallyProtocol") |
| [Follow one moving cell to hear the queue](ray/README.md) | [track_chime_ray.py](ray/track_chime_ray.py) | [1 of 6](../../Rule30/TrackChimeRayClock.lean "Rule30.TrackChimeRayClock") |
| [An alternating patch with its own startup signal](ribbon/README.md) | [track_chime_ribbon.py](ribbon/track_chime_ribbon.py) | [1 of 9](../../Rule30/TrackChimeFrostFlightRibbonResult.lean "Rule30.TrackChimeFrostFlightRibbonResult") |
| [Two clock losses, six samples at a time](short/README.md) | [track_chime_short.py](short/track_chime_short.py) | [1 of 6](../../Rule30/TrackChimeShortResult.lean "Rule30.TrackChimeShortResult") |
| [A missed clock beat can advance the next loss](short_rescue/README.md) | [track_chime_short_rescue.py](short_rescue/track_chime_short_rescue.py) | [1 of 6](../../Rule30/TrackChimeShortRescue.lean "Rule30.TrackChimeShortRescue") |
| [A local pulse train replaces the head timer](sieve/README.md) | [track_chime_sieve.py](sieve/track_chime_sieve.py) | [1 of 8](../../Rule30/TrackChimeSievePulse.lean "Rule30.TrackChimeSievePulse") |
| [Four cells on one row replace a moving reference](slate/README.md) | [track_chime_slate.py](slate/track_chime_slate.py) | [1 of 8](../../Rule30/TrackChimeSlateFace.lean "Rule30.TrackChimeSlateFace") |
| [A one-bit delay for every writer](snap/README.md) | [track_chime_snap.py](snap/track_chime_snap.py) | [1 of 9](../../Rule30/TrackChimeSnapCode.lean "Rule30.TrackChimeSnapCode") |
| [An unbounded wait for a five-zero halt prediction](spindle/README.md) | [track_chime_spindle.py](spindle/track_chime_spindle.py) | [1 of 8](../../Rule30/TrackChimeSpindleTiming.lean "Rule30.TrackChimeSpindleTiming") |
| [A bit travels west at 0.436 cells per tick](sprint/README.md) | [track_chime_sprint.py](sprint/track_chime_sprint.py) | [1 of 9](../../Rule30/TrackChimeSprintHop.lean "Rule30.TrackChimeSprintHop") |
| [Three adjacent Rule 30 cells distinguish zero, one and empty](stencil/README.md) | [track_chime_stencil.py](stencil/track_chime_stencil.py) | [1 of 6](../../Rule30/TrackChimeFrostFlightStencilResult.lean "Rule30.TrackChimeFrostFlightStencilResult") |
| [Three high pulses set a repeating physical alarm](trio/README.md) | [track_chime_trio.py](trio/track_chime_trio.py) | [1 of 4](../../Rule30/TrackChimeTrioAlarm.lean "Rule30.TrackChimeTrioAlarm") |
| [One raw empty bit and its neighboring payload](twins/README.md) | [track_chime_twins.py](twins/track_chime_twins.py) | [1 of 9](../../Rule30/TrackChimeFrostFlightStencilBell.lean "Rule30.TrackChimeFrostFlightStencilBell") |
| [A literal eight-rule input digit reaches a running stationary latch](vane/README.md) | [track_chime_vane.py](vane/track_chime_vane.py) | [1 of 9](../../Rule30/TrackChimeVaneLength.lean "Rule30.TrackChimeVaneLength") |
