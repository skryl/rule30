# Passing a computed bit to the next gate

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Passing a raw result to the next gate](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find FORWARD
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [An expanding array of repeating NOR and OR gates](array/README.md) | [forward_array.py](array/forward_array.py) | [1 of 15](../../Rule30/ForwardPhysical.lean "Rule30.ForwardPhysical") |
| [Programmable registers with three returning bits](balance/README.md) | [forward_balance.py](balance/forward_balance.py) | [1 of 8](../../Rule30/ForwardBalance.lean "Rule30.ForwardBalance") |
| [A queue halt from two local samples](beat/README.md) | [forward_beat.py](beat/forward_beat.py) | [1 of 6](../../Rule30/ForwardBeat.lean "Rule30.ForwardBeat") |
| [One clock distinguishes four kinds of command and an empty tape](bell/README.md) | [forward_bell.py](bell/forward_bell.py) | [1 of 10](../../Rule30/ForwardBellFlight.lean "Rule30.ForwardBellFlight") |
| [A zero test controls a second binary register](borrow/README.md) | [forward_borrow.py](borrow/forward_borrow.py) | [1 of 11](../../Rule30/ForwardBorrow.lean "Rule30.ForwardBorrow") |
| [Reading a queue with simultaneous moving sensors](bounce/README.md) | [forward_bounce.py](bounce/forward_bounce.py) | [1 of 4](../../Rule30/ForwardBounce.lean "Rule30.ForwardBounce") |
| [A second write sends a command to unboundedly many receivers](broadcast/README.md) | [forward_broadcast.py](broadcast/forward_broadcast.py) | [1 of 9](../../Rule30/ForwardBroadcast.lean "Rule30.ForwardBroadcast") |
| [A physical write returns as the next input](carry/README.md) | [forward_carry.py](carry/forward_carry.py) | [1 of 9](../../Rule30/ForwardCarry.lean "Rule30.ForwardCarry") |
| [An old operand selects the next gate](chain/README.md) | [forward_chain.py](chain/forward_chain.py) | [1 of 10](../../Rule30/ForwardChain.lean "Rule30.ForwardChain") |
| [Reading a queue with three timers](delay/README.md) | [forward_delay.py](delay/forward_delay.py) | [1 of 8](../../Rule30/ForwardDelayClock.lean "Rule30.ForwardDelayClock") |
| [Two forward observers of a queue](duet/README.md) | [forward_duet.py](duet/forward_duet.py) · [forward_tandem.py](duet/forward_tandem.py) | [1 of 6](../../Rule30/ForwardTandem.lean "Rule30.ForwardTandem") |
| [Following the next free queue digit](edge/README.md) | [forward_edge.py](edge/forward_edge.py) | [1 of 10](../../Rule30/ForwardEdge.lean "Rule30.ForwardEdge") |
| [A shared zero signals an empty queue](join/README.md) | [forward_join.py](join/forward_join.py) | [1 of 6](../../Rule30/ForwardJoin.lean "Rule30.ForwardJoin") |
| [A single queue front reading on a clock return](knock/README.md) | [forward_knock.py](knock/forward_knock.py) | [1 of 5](../../Rule30/ForwardKnock.lean "Rule30.ForwardKnock") |
| [Two guarded transfers between changing stations](lanes/README.md) | [forward_lanes.py](lanes/forward_lanes.py) | [1 of 8](../../Rule30/ForwardLanes.lean "Rule30.ForwardLanes") |
| [Reading a queue from two pairs of cells](local/README.md) | [forward_local.py](local/forward_local.py) | [1 of 6](../../Rule30/ForwardLocal.lean "Rule30.ForwardLocal") |
| [Fresh raw writes address a second persistent pair](mux/README.md) | [forward_mux.py](mux/forward_mux.py) | [1 of 8](../../Rule30/ForwardMux.lean "Rule30.ForwardMux") |
| [Passing a raw result to the next gate](overview/README.md) | [forward_gate.py](overview/forward_gate.py) | [1 of 3](../../Rule30/Forward.lean "Rule30.Forward") |
| [Reading a queue by following pulses](pulse/README.md) | [forward_pulse.py](pulse/forward_pulse.py) | [1 of 8](../../Rule30/ForwardPulse.lean "Rule30.ForwardPulse") |
| [A changing command with an exact three-tick return](quarter/README.md) | [forward_quarter.py](quarter/forward_quarter.py) | [1 of 8](../../Rule30/ForwardQuarter.lean "Rule30.ForwardQuarter") |
| [Two stationary samples per queue address](queue/README.md) | [forward_queue.py](queue/forward_queue.py) | [1 of 8](../../Rule30/ForwardQueue.lean "Rule30.ForwardQueue") |
| [A written command chooses two remote writes](reach/README.md) | [forward_reach.py](reach/forward_reach.py) | [1 of 10](../../Rule30/ForwardReach.lean "Rule30.ForwardReach") |
| [Growing control words with simultaneous register returns](register/README.md) | [forward_register.py](register/forward_register.py) | [1 of 11](../../Rule30/ForwardRegister.lean "Rule30.ForwardRegister") |
| [A queue halt by meeting the write marker](rhythm/README.md) | [forward_rhythm.py](rhythm/forward_rhythm.py) | [1 of 7](../../Rule30/ForwardRhythm.lean "Rule30.ForwardRhythm") |
| [Four returning cells and a sampled alarm](routes/README.md) | [forward_routes.py](routes/forward_routes.py) | [1 of 6](../../Rule30/ForwardRoutesPhysical.lean "Rule30.ForwardRoutesPhysical") |
| [A scout can recognize a queue contact without counting zeros](scout/README.md) | [forward_scout.py](scout/forward_scout.py) | [1 of 10](../../Rule30/ForwardScout.lean "Rule30.ForwardScout") |
| [Reading a queue in one pass](slice/README.md) | [forward_slice.py](slice/forward_slice.py) | [1 of 14](../../Rule30/ForwardPace.lean "Rule30.ForwardPace") |
| [One queue pair for reading and write timing](solo/README.md) | [forward_solo.py](solo/forward_solo.py) | [1 of 9](../../Rule30/ForwardSolo.lean "Rule30.ForwardSolo") |
| [The last write chooses the next address](storage/README.md) | [forward_storage.py](storage/forward_storage.py) | [1 of 10](../../Rule30/ForwardStorage.lean "Rule30.ForwardStorage") |
| [Two writes and a changing choice on the next visit](switch/README.md) | [forward_switch.py](switch/forward_switch.py) | [1 of 7](../../Rule30/ForwardSwitch.lean "Rule30.ForwardSwitch") |
| [A growing bank that writes the old records again](wall/README.md) | [forward_wall.py](wall/forward_wall.py) | [1 of 10](../../Rule30/ForwardWall.lean "Rule30.ForwardWall") |
| [A westward collision reads the queue input](wave/README.md) | [forward_wave.py](wave/forward_wave.py) | [1 of 9](../../Rule30/ForwardWave.lean "Rule30.ForwardWave") |
| [A cyclic tag stream on westbound Rule 30 pulses](weave/README.md) | [forward_weave.py](weave/forward_weave.py) | [1 of 13](../../Rule30/ForwardWeave.lean "Rule30.ForwardWeave") |
| [A continuous queue halt test](witness/README.md) | [forward_witness.py](witness/forward_witness.py) | [1 of 7](../../Rule30/ForwardWitness.lean "Rule30.ForwardWitness") |
