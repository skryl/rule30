# Signal reloads and one-column observations

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [An active-low relay sender](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find COUPLER
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Adjacent physical inputs for a relay sender](adjacent/README.md) | [coupler_adjacent.py](adjacent/coupler_adjacent.py) | [1 of 2](../../Rule30/CouplerAdjacent.lean "Rule30.CouplerAdjacent") |
| [A nonhalting input reproduces both stationary listeners](afterimage/README.md) | [coupler_afterimage.py](afterimage/coupler_afterimage.py) | [1 of 7](../../Rule30/TrackBeaconCompare.lean "Rule30.TrackBeaconCompare") |
| [Three live bits and an unbounded count of KEEP rounds](archive/README.md) | [coupler_archive.py](archive/coupler_archive.py) | [1 of 4](../../Rule30/CouplerArchiveBarrier.lean "Rule30.CouplerArchiveBarrier") |
| [A stationary read from arbitrarily deep KEEP records](archive_alarm/README.md) | [coupler_archive_alarm.py](archive_alarm/coupler_archive_alarm.py) | [1 of 7](../../Rule30/CouplerArchiveVeto.lean "Rule30.CouplerArchiveVeto") |
| [A three-bit message at one fixed site](archive_pickup/README.md) | [coupler_archive_pickup.py](archive_pickup/coupler_archive_pickup.py) | [1 of 8](../../Rule30/CouplerArchivePickup.lean "Rule30.CouplerArchivePickup") |
| [An input identifier that survives every clock phase](badge/README.md) | [coupler_badge.py](badge/coupler_badge.py) | [1 of 15](../../Rule30/CouplerBadge.lean "Rule30.CouplerBadge") |
| [A physical halt bit on every active eight-rule sweep](beacon/README.md) | [coupler_beacon.py](beacon/coupler_beacon.py) | [1 of 10](../../Rule30/DoubleRelayBobbinTrackTwinSource.lean "Rule30.DoubleRelayBobbinTrackTwinSource") |
| [A stationary one-cell detector with a recurring gate](beat/README.md) | [coupler_beat.py](beat/coupler_beat.py) | [1 of 5](../../Rule30/CouplerBeat.lean "Rule30.CouplerBeat") |
| [Which speeds are impossible at the edge of a clock?](beat_gap/README.md) | [coupler_beat_gap.py](beat_gap/coupler_beat_gap.py) | [1 of 5](../../Rule30/CouplerBeatLedger.lean "Rule30.CouplerBeatLedger") |
| [The first low propagates west at two sites per five ticks](beat_wire/README.md) | [coupler_beat_wire.py](beat_wire/coupler_beat_wire.py) | [1 of 7](../../Rule30/CouplerBeatCarriage.lean "Rule30.CouplerBeatCarriage") |
| [From a visible marker to a causal input](causal/README.md) | [coupler_projection.py](causal/coupler_projection.py) | [1 of 7](../../Rule30/CouplerWindowMarker.lean "Rule30.CouplerWindowMarker") |
| [A ten-cell program that reloads after 22 ticks](cell/README.md) | [coupler_cell.py](cell/coupler_cell.py) | [1 of 4](../../Rule30/CouplerCell.lean "Rule30.CouplerCell") |
| [A delayed one-bit test after 81 or 272 reloads](cell_replay/README.md) | — | [1 of 4](../../Rule30/CouplerCellReplay.lean "Rule30.CouplerCellReplay") |
| [Repeated returns to one stationary column](chorus/README.md) | [coupler_chorus.py](chorus/coupler_chorus.py) | [1 of 10](../../Rule30/CouplerCurrentReach.lean "Rule30.CouplerCurrentReach") |
| [A selectable one-bit return after fresh relay links](climb/README.md) | [coupler_climb.py](climb/coupler_climb.py) | [1 of 5](../../Rule30/CanalClimbTable.lean "Rule30.CanalClimbTable") |
| [When can a gate wait forever?](compact/README.md) | — | [1 of 8](../../Rule30/CouplerCompactTable.lean "Rule30.CouplerCompactTable") |
| [A fixed station reads a later generated copy](copy/README.md) | [coupler_copy.py](copy/coupler_copy.py) | [1 of 7](../../Rule30/CouplerCopySource.lean "Rule30.CouplerCopySource") |
| [Exactly one trajectory of complete relay packets](copy_chain/README.md) | [coupler_copy_chain.py](copy_chain/coupler_copy_chain.py) | [1 of 8](../../Rule30/WatchHeadCanalPacket.lean "Rule30.WatchHeadCanalPacket") |
| [A clock receiver with arbitrarily many fresh inputs](corridor/README.md) | [coupler_corridor.py](corridor/coupler_corridor.py) | [1 of 6](../../Rule30/CompassQueueFlareKeyTable.lean "Rule30.CompassQueueFlareKeyTable") |
| [A growing clock channel for every two-record input](corridor_live/README.md) | [coupler_corridor_live.py](corridor_live/coupler_corridor_live.py) | [1 of 6](../../Rule30/CouplerCorridorBobbin.lean "Rule30.CouplerCorridorBobbin") |
| [A live endpoint for a growing clock channel](corridor_terminal/README.md) | [coupler_corridor_terminal.py](corridor_terminal/coupler_corridor_terminal.py) | [1 of 6](../../Rule30/CouplerCorridorSocket.lean "Rule30.CouplerCorridorSocket") |
| [A fixed receiver for a generated five-rule comparison](crown/README.md) | [coupler_crown.py](crown/coupler_crown.py) | [1 of 5](../../Rule30/CouplerCrownBoard.lean "Rule30.CouplerCrownBoard") |
| [A generated eight-rule marker controls repeated clock crossings](current/README.md) | [coupler_current.py](current/coupler_current.py) | [1 of 8](../../Rule30/CouplerCurrent.lean "Rule30.CouplerCurrent") |
| [The half-line problem for indefinite reload](drive/README.md) | [coupler_drive.py](drive/coupler_drive.py) | [1 of 4](../../Rule30/CouplerCellHalf.lean "Rule30.CouplerCellHalf") |
| [One-column test for indefinite reload](drive_graph/README.md) | — | [1 of 6](../../Rule30/CouplerDriveRoot.lean "Rule30.CouplerDriveRoot") |
| [One periodic word lets a gate wait indefinitely](dual/README.md) | [coupler_dual.py](dual/coupler_dual.py) | [1 of 5](../../Rule30/CouplerDualResult.lean "Rule30.CouplerDualResult") |
| [Read 1000 twice at the origin](echo/README.md) | [coupler_echo.py](echo/coupler_echo.py) | [1 of 10](../../Rule30/CouplerEcho.lean "Rule30.CouplerEcho") |
| [What the first full queue clearance can tell us](fit/README.md) | [coupler_fit.py](fit/coupler_fit.py) | [1 of 7](../../Rule30/CouplerFitBoard.lean "Rule30.CouplerFitBoard") |
| [A common launch for all four generated pairs](fixed_pair/README.md) | [coupler_fixed_pair.py](fixed_pair/coupler_fixed_pair.py) | [1 of 9](../../Rule30/CouplerDartResult.lean "Rule30.CouplerDartResult") |
| [A missed clock contact and a physical 0110 write](flare_mark/README.md) | [coupler_flare_mark.py](flare_mark/coupler_flare_mark.py) | [Open](../../Rule30/CouplerFlareResult.lean "Rule30.CouplerFlareResult") |
| [Recovering four signal bits at one fixed cell](flare_radio/README.md) | [coupler_flare_radio.py](flare_radio/coupler_flare_radio.py) | [Open](../../Rule30/CouplerFlareRadio.lean "Rule30.CouplerFlareRadio") |
| [One column sees the same word after two queue writes](flare_repeat/README.md) | [coupler_flare_repeat.py](flare_repeat/coupler_flare_repeat.py) | [Open](../../Rule30/CouplerFlareRepeat.lean "Rule30.CouplerFlareRepeat") |
| [A clock reads five adjacent cells every 16 ticks](flute/README.md) | [coupler_flute.py](flute/coupler_flute.py) | [1 of 5](../../Rule30/CouplerFlute.lean "Rule30.CouplerFlute") |
| [A generated NAND bit controls the next read](flute_pins/README.md) | [coupler_flute_pins.py](flute_pins/coupler_flute_pins.py) | [1 of 5](../../Rule30/CouplerFluteLock.lean "Rule30.CouplerFluteLock") |
| [Writing a raw sample back to a live register](fresh/README.md) | [coupler_fresh.py](fresh/coupler_fresh.py) | [1 of 4](../../Rule30/CouplerFresh.lean "Rule30.CouplerFresh") |
| [Repeating deep reads and writes on one orbit](fresh_repeat/README.md) | [coupler_fresh_repeat.py](fresh_repeat/coupler_fresh_repeat.py) | [1 of 6](../../Rule30/CouplerFreshPool.lean "Rule30.CouplerFreshPool") |
| [Two live bits at an exact moving date](fresh_speed/README.md) | [coupler_fresh_speed.py](fresh_speed/coupler_fresh_speed.py) | [1 of 6](../../Rule30/CouplerFreshSpeed.lean "Rule30.CouplerFreshSpeed") |
| [Five head samples replace the sweep clock](gate/README.md) | [coupler_gate.py](gate/coupler_gate.py) | [1 of 13](../../Rule30/DoubleRelayBobbinTrackTwinSource.lean "Rule30.DoubleRelayBobbinTrackTwinSource") |
| [Interrupting a clock before its scheduled stop](interrupt/README.md) | [coupler_interrupt.py](interrupt/coupler_interrupt.py) · [coupler_interrupt_compare.py](interrupt/coupler_interrupt_compare.py) · [coupler_interrupt_parity.py](interrupt/coupler_interrupt_parity.py) · [coupler_interrupt_two.py](interrupt/coupler_interrupt_two.py) | [1 of 18](../../Rule30/CouplerInterruptTwoTable.lean "Rule30.CouplerInterruptTwoTable") |
| [Two neighboring bits control a later result](interrupt_pair/README.md) | [coupler_interrupt_pair.py](interrupt_pair/coupler_interrupt_pair.py) | [1 of 5](../../Rule30/CouplerInterruptCancel.lean "Rule30.CouplerInterruptCancel") |
| [Three possible precursors to a gate opening](lead/README.md) | [coupler_lead.py](lead/coupler_lead.py) | [1 of 8](../../Rule30/CouplerLead.lean "Rule30.CouplerLead") |
| [A two-tick NAND wire with a free eastern suffix](nand/README.md) | [coupler_nand.py](nand/coupler_nand.py) | [1 of 5](../../Rule30/CouplerNand.lean "Rule30.CouplerNand") |
| [An active-low relay sender](overview/README.md) | [coupler.py](overview/coupler.py) | [1 of 3](../../Rule30/CouplerPlate.lean "Rule30.CouplerPlate") |
| [Exact time needed to read a clock phase](phase/README.md) | — | [1 of 2](../../Rule30/CouplerPhase.lean "Rule30.CouplerPhase") |
| [When is the second operand a queue tap?](rank/README.md) | [coupler_rank.py](rank/coupler_rank.py) | [1 of 10](../../Rule30/CouplerRankFuse.lean "Rule30.CouplerRankFuse") |
| [How late can one bit prevent the first relay report?](ray/README.md) | [coupler_ray.py](ray/coupler_ray.py) | [1 of 3](../../Rule30/CouplerWindowLimit.lean "Rule30.CouplerWindowLimit") |
| [A stationary bit detects a generated flag](reed/README.md) | [coupler_reed.py](reed/coupler_reed.py) | [1 of 9](../../Rule30/CouplerReed.lean "Rule30.CouplerReed") |
| [Separate input orbits on the eight-appendant clock](seal/README.md) | [coupler_seal.py](seal/coupler_seal.py) | [1 of 9](../../Rule30/CouplerSealCode.lean "Rule30.CouplerSealCode") |
| [A finite input identifier travels with the queue release](stamp/README.md) | [coupler_stamp.py](stamp/coupler_stamp.py) | [1 of 6](../../Rule30/CouplerStampRead.lean "Rule30.CouplerStampRead") |
| [A single generated bit at the next relay station](station/README.md) | [coupler_station.py](station/coupler_station.py) | [1 of 6](../../Rule30/CouplerStationReturn.lean "Rule30.CouplerStationReturn") |
| [A sharp inverse bound from an alternating background](stripe/README.md) | [coupler_stripe.py](stripe/coupler_stripe.py) | [1 of 5](../../Rule30/CouplerStripeGate.lean "Rule30.CouplerStripeGate") |
| [Addition followed by two physical decisions](stripe_abacus/README.md) | [coupler_stripe_abacus.py](stripe_abacus/coupler_stripe_abacus.py) | [1 of 13](../../Rule30/Counter.lean "Rule30.Counter") |
| [A comparison that writes one bit and preserves a whole register](stripe_bank/README.md) | [coupler_stripe_bank.py](stripe_bank/coupler_stripe_bank.py) · [coupler_stripe_bank_clock.py](stripe_bank/coupler_stripe_bank_clock.py) · [coupler_stripe_bank_degree.py](stripe_bank/coupler_stripe_bank_degree.py) · [coupler_stripe_bank_gate.py](stripe_bank/coupler_stripe_bank_gate.py) · [coupler_stripe_bank_link.py](stripe_bank/coupler_stripe_bank_link.py) · [coupler_stripe_bank_pin.py](stripe_bank/coupler_stripe_bank_pin.py) · [coupler_stripe_bank_window.py](stripe_bank/coupler_stripe_bank_window.py) | [1 of 13](../../Rule30/CouplerStripeBankShape.lean "Rule30.CouplerStripeBankShape") |
| [Reading the retained sum through two adjacent moving sites](stripe_bridge/README.md) | [coupler_stripe_bridge.py](stripe_bridge/coupler_stripe_bridge.py) | [1 of 12](../../Rule30/RawCounter.lean "Rule30.RawCounter") |
| [A receiver that can wait forever](stripe_dock/README.md) | [coupler_stripe_dock.py](stripe_dock/coupler_stripe_dock.py) | [1 of 7](../../Rule30/CouplerStripeDockResult.lean "Rule30.CouplerStripeDockResult") |
| [Two sparse address lanes and one physical comparison](stripe_duplex/README.md) | [coupler_stripe_duplex.py](stripe_duplex/coupler_stripe_duplex.py) | [1 of 10](../../Rule30/CouplerStripeDuplexWire.lean "Rule30.CouplerStripeDuplexWire") |
| [Growing the addition register on the orbit](stripe_forge/README.md) | [coupler_stripe_forge.py](stripe_forge/coupler_stripe_forge.py) | [1 of 9](../../Rule30/CouplerStripeForgeCharge.lean "Rule30.CouplerStripeForgeCharge") |
| [A stored OR changes an unbounded physical spacing](stripe_halo/README.md) | [coupler_stripe_halo.py](stripe_halo/coupler_stripe_halo.py) | [1 of 12](../../Rule30/CouplerStripeHaloLoad.lean "Rule30.CouplerStripeHaloLoad") |
| [Two input cells switch on a growing western word](stripe_ignition/README.md) | [coupler_stripe_ignition.py](stripe_ignition/coupler_stripe_ignition.py) | [1 of 6](../../Rule30/BobbinLogicTailPrimeEpochSwitchStripInverse.lean "Rule30.BobbinLogicTailPrimeEpochSwitchStripInverse") |
| [Four recurring instructions at every growing register](stripe_quartet/README.md) | [coupler_stripe_quartet.py](stripe_quartet/coupler_stripe_quartet.py) · [coupler_stripe_quartet_carry.py](stripe_quartet/coupler_stripe_quartet_carry.py) · [coupler_stripe_quartet_carry_table.py](stripe_quartet/coupler_stripe_quartet_carry_table.py) · [coupler_stripe_quartet_signal.py](stripe_quartet/coupler_stripe_quartet_signal.py) · [coupler_stripe_quartet_signal_table.py](stripe_quartet/coupler_stripe_quartet_signal_table.py) · [coupler_stripe_quartet_table.py](stripe_quartet/coupler_stripe_quartet_table.py) | [1 of 9](../../Rule30/CouplerStripeQuartetGate.lean "Rule30.CouplerStripeQuartetGate") |
| [Two lanes of physical writes from one sparse command](stripe_relay/README.md) | [coupler_stripe_relay.py](stripe_relay/coupler_stripe_relay.py) | [1 of 4](../../Rule30/CouplerStripeRelayLink.lean "Rule30.CouplerStripeRelayLink") |
| [A changed record chooses the next write](stripe_select/README.md) | [coupler_stripe_select.py](stripe_select/coupler_stripe_select.py) · [coupler_stripe_select_bank.py](stripe_select/coupler_stripe_select_bank.py) · [coupler_stripe_select_bank_cascade.py](stripe_select/coupler_stripe_select_bank_cascade.py) · [coupler_stripe_select_bank_relay.py](stripe_select/coupler_stripe_select_bank_relay.py) · [coupler_stripe_select_code.py](stripe_select/coupler_stripe_select_code.py) · [coupler_stripe_select_gate.py](stripe_select/coupler_stripe_select_gate.py) · [coupler_stripe_select_latch.py](stripe_select/coupler_stripe_select_latch.py) · [coupler_stripe_select_rearm.py](stripe_select/coupler_stripe_select_rearm.py) · [coupler_stripe_select_return.py](stripe_select/coupler_stripe_select_return.py) · [coupler_stripe_select_trail.py](stripe_select/coupler_stripe_select_trail.py) | [1 of 5](../../Rule30/CouplerStripeSelectExchange.lean "Rule30.CouplerStripeSelectExchange") |
| [A clock boundary falls behind a queue moving one site per tick](stripe_speed/README.md) | — | [1 of 9](../../Rule30/CouplerStripeVisits.lean "Rule30.CouplerStripeVisits") |
| [A computed bit starts a second countdown](stripe_splice/README.md) | [coupler_stripe_splice.py](stripe_splice/coupler_stripe_splice.py) | [1 of 5](../../Rule30/CouplerStripeSpliceProgram.lean "Rule30.CouplerStripeSpliceProgram") |
| [A physical address switch and a nine-cell arrival signal](stripe_switch/README.md) | [coupler_stripe_switch.py](stripe_switch/coupler_stripe_switch.py) · [coupler_stripe_switch_arrival.py](stripe_switch/coupler_stripe_switch_arrival.py) · [coupler_stripe_switch_register.py](stripe_switch/coupler_stripe_switch_register.py) · [coupler_stripe_switch_table.py](stripe_switch/coupler_stripe_switch_table.py) · [coupler_stripe_switch_tower.py](stripe_switch/coupler_stripe_switch_tower.py) · [coupler_stripe_switch_triple.py](stripe_switch/coupler_stripe_switch_triple.py) | [1 of 8](../../Rule30/CouplerStripeSwitchResult.lean "Rule30.CouplerStripeSwitchResult") |
| [A recurring gate on three rays](stripe_valve/README.md) | [coupler_stripe_valve.py](stripe_valve/coupler_stripe_valve.py) | [Open](../../Rule30/CouplerStripeValveResult.lean "Rule30.CouplerStripeValveResult") |
| [A reusable two-cell instruction and a choice of counter inputs](stripe_weft/README.md) | [coupler_stripe_weft.py](stripe_weft/coupler_stripe_weft.py) | [1 of 8](../../Rule30/CouplerStripeWeftChain.lean "Rule30.CouplerStripeWeftChain") |
| [A generated command returns through the active half of the tape](study_return/README.md) | [coupler_return.py](study_return/coupler_return.py) | [1 of 6](../../Rule30/DoubleRelayBobbinTrack.lean "Rule30.DoubleRelayBobbinTrack") |
| [Repeated westbound signals from an eight-rule data bit](surge/README.md) | [coupler_surge.py](surge/coupler_surge.py) | [1 of 9](../../Rule30/CopperGuardKnock.lean "Rule30.CopperGuardKnock") |
| [A clock waits through arbitrarily many writes of a draining program](tide/README.md) | [coupler_tide.py](tide/coupler_tide.py) | [Open](../../Rule30/CouplerTideResult.lean "Rule30.CouplerTideResult") |
| [A five-rule comparison after arbitrarily many earlier writes](trail/README.md) | [coupler_trail.py](trail/coupler_trail.py) | [1 of 9](../../Rule30/CouplerTrailBoard.lean "Rule30.CouplerTrailBoard") |
| [Three inputs, one late voltage](triad/README.md) | [coupler_triad.py](triad/coupler_triad.py) | [1 of 7](../../Rule30/CouplerTriad.lean "Rule30.CouplerTriad") |
| [A single stationary column detects four generated reads](vertical/README.md) | [coupler_vertical.py](vertical/coupler_vertical.py) | [1 of 12](../../Rule30/CopperDuoEncode.lean "Rule30.CopperDuoEncode") |
| [Two chances per cycle to activate a relay station](wake/README.md) | [coupler_wake.py](wake/coupler_wake.py) | [1 of 5](../../Rule30/CouplerWakeTable.lean "Rule30.CouplerWakeTable") |
| [A single low opens a clock boundary](wicket/README.md) | [coupler_wicket.py](wicket/coupler_wicket.py) | [1 of 5](../../Rule30/CouplerWicket.lean "Rule30.CouplerWicket") |
| [A fixed marker two ticks before contact](window/README.md) | [coupler_window.py](window/coupler_window.py) | [1 of 4](../../Rule30/CouplerWindow.lean "Rule30.CouplerWindow") |
| [The exact language of a pair of Rule 30 columns](words/README.md) | [coupler_words.py](words/coupler_words.py) | [1 of 4](../../Rule30/CouplerDualGrammar.lean "Rule30.CouplerDualGrammar") |
