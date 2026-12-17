# How a mark stops a local oscillator

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [A local oscillator that cannot recover after a mark](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find QUICK_STOP
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [A limit on fixed-head reads under the eleven-tick clock](aperture/README.md) | [quick_stop_aperture.py](aperture/quick_stop_aperture.py) | [1 of 8](../../Rule30/QuickStopAperture.lean "Rule30.QuickStopAperture") |
| [Two generated writes land on the heartbeat](beat/README.md) | [quick_stop_beat.py](beat/quick_stop_beat.py) | [Open](../../Rule30/QuickStopBeatPhase.lean "Rule30.QuickStopBeatPhase") |
| [Either writer can break the clock after two misses](binary/README.md) | [quick_stop_binary.py](binary/quick_stop_binary.py) | [1 of 2](../../Rule30/CompassQueueBinaryClock.lean "Rule30.CompassQueueBinaryClock") |
| [A two-site head timed by the alarm clock](cadence/README.md) | [quick_stop_cadence.py](cadence/quick_stop_cadence.py) | [1 of 10](../../Rule30/QuickStopCadenceResult.lean "Rule30.QuickStopCadenceResult") |
| [A moving queue on every beat of the stationary clock](cadence_duet/README.md) | [quick_stop_cadence_duet.py](cadence_duet/quick_stop_cadence_duet.py) | [1 of 7](../../Rule30/QuickStopCadenceDuetVertical.lean "Rule30.QuickStopCadenceDuetVertical") |
| [A generated bit chooses between silence and a clock interruption](cadence_duplex/README.md) | [quick_stop_cadence_duplex.py](cadence_duplex/quick_stop_cadence_duplex.py) | [1 of 7](../../Rule30/QuickStopCadenceDuplexSignal.lean "Rule30.QuickStopCadenceDuplexSignal") |
| [Where the eleven-tick strip ends](cadence_edge/README.md) | [quick_stop_cadence_edge.py](cadence_edge/quick_stop_cadence_edge.py) | [1 of 4](../../Rule30/QuickStopCadenceEdgeResult.lean "Rule30.QuickStopCadenceEdgeResult") |
| [Two independent write selectors in one Rule 30 installation](cadence_inputs/README.md) | [quick_stop_cadence_inputs.py](cadence_inputs/quick_stop_cadence_inputs.py) | [1 of 7](../../Rule30/QuickStopCadence.lean "Rule30.QuickStopCadence") |
| [One controlled bit on the eleven-tick oscillator](cadence_memory/README.md) | [quick_stop_cadence_memory.py](cadence_memory/quick_stop_cadence_memory.py) | [1 of 4](../../Rule30/QuickStopCadenceMemoryTable.lean "Rule30.QuickStopCadenceMemoryTable") |
| [A computed bit can change whether a clock ever stops](cadence_parity/README.md) | [quick_stop_cadence_parity.py](cadence_parity/quick_stop_cadence_parity.py) | [1 of 5](../../Rule30/QuickStopCadenceParityResult.lean "Rule30.QuickStopCadenceParityResult") |
| [All sixteen four-bit tapes on one fixed board](cadence_plane/README.md) | [quick_stop_cadence_plane.py](cadence_plane/quick_stop_cadence_plane.py) | [1 of 5](../../Rule30/QuickStopCadencePlaneResult.lean "Rule30.QuickStopCadencePlaneResult") |
| [A reserved 11 write breaks the clock](chime/README.md) | [quick_stop_chime.py](chime/quick_stop_chime.py) | [Open](../../Rule30/QuickStopChimeAbsent.lean "Rule30.QuickStopChimeAbsent") |
| [A reserved write among unbounded ordinary writes](chime_stream/README.md) | [quick_stop_chime_stream.py](chime_stream/quick_stop_chime_stream.py) | [Open](../../Rule30/QuickStopChimeStreamResult.lean "Rule30.QuickStopChimeStreamResult") |
| [One initial bit selects a first break among 67 dates](chord/README.md) | [quick_stop_chord.py](chord/quick_stop_chord.py) | [1 of 4](../../Rule30/QuickStopChordResult.lean "Rule30.QuickStopChordResult") |
| [A generated second chance breaks the clock](four/README.md) | [quick_stop_four.py](four/quick_stop_four.py) | [1 of 2](../../Rule30/CompassQueueFourClock.lean "Rule30.CompassQueueFourClock") |
| [The clock reads the evolving row](free/README.md) | [quick_stop_free.py](free/quick_stop_free.py) | [1 of 3](../../Rule30/QuickStopFreeCode.lean "Rule30.QuickStopFreeCode") |
| [How far can one initial bit reach?](free_boundary/README.md) | — | [1 of 6](../../Rule30/QuickStopFreeSpanTree.lean "Rule30.QuickStopFreeSpanTree") |
| [A changing input under a steady clock](free_fresh/README.md) | [quick_stop_free_fresh.py](free_fresh/quick_stop_free_fresh.py) | [1 of 7](../../Rule30/QuickStopFreeFresh.lean "Rule30.QuickStopFreeFresh") |
| [A five-sample early warning at site 20](free_lead/README.md) | [quick_stop_free_lead.py](free_lead/quick_stop_free_lead.py) | [Open](../../Rule30/QuickStopFreeLeadSharp.lean "Rule30.QuickStopFreeLeadSharp") |
| [A local warning 43 ticks before a site 3 break](free_look/README.md) | [quick_stop_free_look.py](free_look/quick_stop_free_look.py) | [Open](../../Rule30/QuickStopFreeLookQueue.lean "Rule30.QuickStopFreeLookQueue") |
| [Which prefixes can decide the clock?](free_map/README.md) | [quick_stop_free_map.py](free_map/quick_stop_free_map.py) | [Open](../../Rule30/QuickStopFreeMapReader.lean "Rule30.QuickStopFreeMapReader") |
| [One break with an infinite past](free_past/README.md) | — | [1 of 3](../../Rule30/QuickStopFreeSpanExit.lean "Rule30.QuickStopFreeSpanExit") |
| [A finite sign that the site 3 clock will stay in phase](free_perch/README.md) | [quick_stop_free_perch.py](free_perch/quick_stop_free_perch.py) | [1 of 6](../../Rule30/QuickStopFreePerch.lean "Rule30.QuickStopFreePerch") |
| [Every shorter wait is possible](free_span/README.md) | [quick_stop_free_span.py](free_span/quick_stop_free_span.py) | [1 of 3](../../Rule30/QuickStopFreeSpan.lean "Rule30.QuickStopFreeSpan") |
| [Reverse a single sample of the site 3 clock](free_ten/README.md) | [quick_stop_free_ten.py](free_ten/quick_stop_free_ten.py) | [Open](../../Rule30/QuickStopFreeTenSharp.lean "Rule30.QuickStopFreeTenSharp") |
| [Recovering a clock break after the fact](free_trace/README.md) | [quick_stop_free_trace.py](free_trace/quick_stop_free_trace.py) | [1 of 7](../../Rule30/QuickStopFreeTraceStatus.lean "Rule30.QuickStopFreeTraceStatus") |
| [The early-warning oscillator never recovers](free_twenty/README.md) | [quick_stop_free_twenty.py](free_twenty/quick_stop_free_twenty.py) | [Open](../../Rule30/QuickStopFreeTwentyResult.lean "Rule30.QuickStopFreeTwentyResult") |
| [Two possible first issues after three misses](free_wave/README.md) | [quick_stop_free_wave.py](free_wave/quick_stop_free_wave.py) | [Open](../../Rule30/QuickStopFreeWavePair.lean "Rule30.QuickStopFreeWavePair") |
| [A two-symbol cyclic tag queue with an eleven-tick turnaround](loopback/README.md) | [quick_stop_loopback.py](loopback/quick_stop_loopback.py) | [1 of 4](../../Rule30/QuickStopLoopbackStep.lean "Rule30.QuickStopLoopbackStep") |
| [A local oscillator that cannot recover after a mark](overview/README.md) | [quick_stop.py](overview/quick_stop.py) | [1 of 4](../../Rule30/QuickStopFlagsEdit.lean "Rule30.QuickStopFlagsEdit") |
| [Two input bits choose both writes at initialization](pair_feed/README.md) | [quick_stop_pair_feed.py](pair_feed/quick_stop_pair_feed.py) | [1 of 6](../../Rule30/QuickStopPairFeedResult.lean "Rule30.QuickStopPairFeedResult") |
| [A generated queue head breaks a stationary clock](queue/README.md) | [quick_stop_queue.py](queue/quick_stop_queue.py) | [Open](../../Rule30/QuickStopQueueResult.lean "Rule30.QuickStopQueueResult") |
| [Three ordered candidates followed by arbitrary unmarked data](shelf/README.md) | [quick_stop_shelf.py](shelf/quick_stop_shelf.py) | [Open](../../Rule30/QuickStopShelfRadius.lean "Rule30.QuickStopShelfRadius") |
| [Two writes through the same stationary queue](tandem/README.md) | [quick_stop_tandem.py](tandem/quick_stop_tandem.py) | [1 of 6](../../Rule30/QuickStopTandemResult.lean "Rule30.QuickStopTandemResult") |
| [Three physical queue bits at fixed sites](triplet/README.md) | [quick_stop_triplet.py](triplet/quick_stop_triplet.py) | [1 of 5](../../Rule30/QuickStopTripletStep.lean "Rule30.QuickStopTripletStep") |
| [Why the three-bit queue needs a new length flag](triplet_limit/README.md) | [quick_stop_triplet_limit.py](triplet_limit/quick_stop_triplet_limit.py) | [1 of 3](../../Rule30/QuickStopTripletLimitTable.lean "Rule30.QuickStopTripletLimitTable") |
| [A moving queue controls a stationary queue through a relay](tripwire/README.md) | [quick_stop_tripwire.py](tripwire/quick_stop_tripwire.py) | [1 of 8](../../Rule30/QuickStopTripwireTable.lean "Rule30.QuickStopTripwireTable") |
| [The moving queue sends a stop packet](tripwire_exchange/README.md) | [quick_stop_tripwire_exchange.py](tripwire_exchange/quick_stop_tripwire_exchange.py) | [1 of 6](../../Rule30/QuickStopTripwireExchangeBeat.lean "Rule30.QuickStopTripwireExchangeBeat") |
| [A stop packet that needs no clock phase](tripwire_pulse/README.md) | [quick_stop_tripwire_pulse.py](tripwire_pulse/quick_stop_tripwire_pulse.py) | [1 of 5](../../Rule30/QuickStopTripwirePulseAccess.lean "Rule30.QuickStopTripwirePulseAccess") |
| [When a relay can release its stored bit](tripwire_window/README.md) | [quick_stop_tripwire_window.py](tripwire_window/quick_stop_tripwire_window.py) | [1 of 6](../../Rule30/QuickStopTripwireWindowCheck.lean "Rule30.QuickStopTripwireWindowCheck") |
