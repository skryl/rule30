# General

[All topics](../README.md) · [Build guide](../../guide/build.md)

| Notes | Scripts |
| --- | --- |
| [Adding a countdown to a register](accumulator/README.md) | [accumulator.py](accumulator/accumulator.py) |
| [Every four-cell action on one orbit](actions/README.md) | [actions.py](actions/actions.py) |
| [Selector cells change when a register reads a command](addressing/README.md) | [addressed.py](addressing/addressed.py) |
| [A tape that keeps growing after the program ends](append/README.md) | [recurrent_append.py](append/recurrent_append.py) |
| [Growing storage and physical counter feedback](archive/README.md) | [archive.py](archive/archive.py) · [raw_counter.py](archive/raw_counter.py) |
| [A three-state transducer and a growing clock in Rule 30](arithmetic/README.md) | — |
| [Two writes to the same pair and a return to the next gate](bank/README.md) | [recurrent_bank.py](bank/recurrent_bank.py) |
| [Reading the whole sequence of writes at one time](bank_snapshots/README.md) | — |
| [How far the eight-tick alarm reaches](beat_reach/README.md) | [beat_reach.py](beat_reach/beat_reach.py) |
| [When the period-80 receiver stays quiet](beat_wake/README.md) | [beat_wake.py](beat_wake/beat_wake.py) |
| [Exact exterior classes for six short inputs](boundary_search/README.md) | [boundary_search.py](boundary_search/boundary_search.py) |
| [Four limits on Rule 30 computer designs](bounds/README.md) | — |
| [A loop of conditional tests](branches/README.md) | [branch.py](branches/branch.py) |
| [Stationary capture of generated candidates](capture/README.md) | [capture.py](capture/capture.py) · [wide_capture.py](capture/wide_capture.py) |
| [A moving signal and a persistent NAND output](carrier/README.md) | [carrier.py](carrier/carrier.py) |
| [Can Rule 30's center eventually repeat?](center/README.md) | [center_certificate.py](center/center_certificate.py) |
| [A computed selector that feeds the next crossing forever](chain/README.md) | [selector_chain.py](chain/selector_chain.py) |
| [Packet widths and wire transitions](channel/README.md) | [channel.py](channel/channel.py) |
| [Period-17 gates and a delayed NAND link](clock_tiles/README.md) | [clock_tiles.py](clock_tiles/clock_tiles.py) · [nand_link.py](clock_tiles/nand_link.py) |
| [A clock that can control another instruction](clocks/README.md) | [clock4.py](clocks/clock4.py) · [phase_latch.py](clocks/phase_latch.py) |
| [Registers that change during a countdown](control/README.md) | [counter_program.py](control/counter_program.py) · [toffoli_countdown.py](control/toffoli_countdown.py) |
| [Which words can distinguish a halt?](cook/README.md) | [cook.py](cook/cook.py) |
| [Can a repeating clock screen out false alarms?](cook_clock/README.md) | [cook_clock.py](cook_clock/cook_clock.py) |
| [What if the moving detector remembers its readings?](cook_monitor/README.md) | [cook_monitor.py](cook_monitor/cook_monitor.py) |
| [Two countdowns, one three-state program](counted/README.md) | [counted.py](counted/counted.py) · [wire.py](counted/wire.py) |
| [Two copies from a finite Rule 30 seed](counter/README.md) | [fanout.py](counter/fanout.py) |
| [Two coupled writable registers in 42 cells](coupled/README.md) | [coupled.py](coupled/coupled.py) |
| [A growing array of two-input gates](coupled_read/README.md) | [recurrent_couple.py](coupled_read/recurrent_couple.py) |
| [A computed bit becomes a moving register's next instruction](crossing/README.md) | [crossing.py](crossing/crossing.py) |
| [What a diagonal scan can remember](diagonal_blocks/README.md) | — |
| [A written digit controls the next borrow](diamond/README.md) | [diamond.py](diamond/diamond.py) |
| [A unique final one for any marked cyclic tag system](drain/README.md) | [drain.py](drain/drain.py) |
| [Two writable bits on one Rule 30 orbit](dual/README.md) | [dual.py](dual/dual.py) |
| [Two passes over independently chosen pairs](dual_tape/README.md) | [recurrent_dual.py](dual_tape/recurrent_dual.py) |
| [All four-state automata on the same clock](duet_clock/README.md) | [duet_clock.py](duet_clock/duet_clock.py) |
| [Reusing a written cell in an unbounded chain](dyadic_chain/README.md) | [dyadic_chain.py](dyadic_chain/dyadic_chain.py) |
| [A second write at every new address](echo_archive/README.md) | [echo_archive.py](echo_archive/echo_archive.py) |
| [A NAND cell chooses both inputs of the next gate](echo_path/README.md) | [echo_path.py](echo_path/echo_path.py) |
| [Three raw bits return at three times the spacing](edge_train/README.md) | [edge_train.py](edge_train/edge_train.py) |
| [Bounded searches and performance comparisons](experiments/README.md) | [experiments.py](experiments/experiments.py) |
| [Can Rule 30 read a bit it just wrote?](feedback/README.md) | [feedback.py](feedback/feedback.py) · [stationary.py](feedback/stationary.py) |
| [A copied operand controls a temporary write](fetch/README.md) | [fetch.py](fetch/fetch.py) |
| [Arbitrary Boolean formulas from individual input cells](five_pulse/README.md) | [five_pulse.py](five_pulse/five_pulse.py) |
| [A computed bit selects the direction of a Rule 30 register](fork_loop/README.md) | [fork_loop.py](fork_loop/fork_loop.py) |
| [Four decrements on the same digits](four/README.md) | [four.py](four/four.py) |
| [A growing word feeds reusable registers](fresh_storage/README.md) | [fresh.py](fresh_storage/fresh.py) |
| [An indefinitely rewritten word on fixed periodic backgrounds](growing_word/README.md) | [diagonal.py](growing_word/diagonal.py) |
| [Counts and spacings in a candidate periodic tail](high_notes/README.md) | — |
| [Compare two distances in Rule 30](junction/README.md) | [junction.py](junction/junction.py) |
| [Spatial periods and the weight of a temporal cycle](lift_notes/README.md) | — |
| [A computed bit selects the next physical read](live_feedback/README.md) | [live_feedback.py](live_feedback/live_feedback.py) |
| [Four raw bits and 65,536 Boolean functions](lookup/README.md) | [lookup.py](lookup/lookup.py) |
| [A one-bit loop that reads its own writes indefinitely](loop/README.md) | [loop.py](loop/loop.py) |
| [Catching the positive-speed Rule 30 register](marker_track/README.md) | [marker_track.py](marker_track/marker_track.py) |
| [A 28-tick stored-target machine](mini/README.md) | [mini.py](mini/mini.py) |
| [The same target receives a late nonlinear write](mini_contact/README.md) | [mini_contact.py](mini_contact/mini_contact.py) |
| [Computed controls for a second write](nand_fuse/README.md) | [nand_fuse.py](nand_fuse/nand_fuse.py) |
| [NAND selects between two preloaded commands](nand_pair/README.md) | [nand_pair.py](nand_pair/nand_pair.py) |
| [A NAND store that reads a changed command again](nand_store/README.md) | [nand_store.py](nand_store/nand_store.py) |
| [A second sweep reads and rewrites the first sweep's outputs](nand_sweeps/README.md) | [nand_sweeps.py](nand_sweeps/nand_sweeps.py) |
| [Carrying a NOR answer through an infinite sequence of commands](nor_chain/README.md) | [nor_chain.py](nor_chain/nor_chain.py) |
| [Simultaneous command updates with a computed selector](nor_dual/README.md) | [nor_dual.py](nor_dual/nor_dual.py) |
| [A computed NOR answer selects a new destination](nor_handoff/README.md) | [nor_handoff.py](nor_handoff/nor_handoff.py) |
| [A NOR result selects which command changes](nor_router/README.md) | [nor_router.py](nor_router/nor_router.py) |
| [NOR writes and repeated reads on a one-site seed](nor_sweeps/README.md) | [nor_sweep.py](nor_sweeps/nor_sweep.py) |
| [Reading a marked queue with one external counter](one_counter/README.md) | [one_counter.py](one_counter/one_counter.py) |
| [Sampling one finite light cone](orbits/README.md) | [orbits.py](orbits/orbits.py) |
| [A programmable moving boundary](packet_diagonal/README.md) | [packet_diagonal.py](packet_diagonal/packet_diagonal.py) |
| [Stored targets without a last record](packet_supply/README.md) | [packet_supply.py](packet_supply/packet_supply.py) |
| [A stored target becomes the next operand](packet_target/README.md) | [packet_target.py](packet_target/packet_target.py) |
| [Programming Rule 30 with packets](packets/README.md) | [relay.py](packets/relay.py) · [relay_lean.py](packets/relay_lean.py) · [wire_machine_search.py](packets/wire_machine_search.py) |
| [Recognizing silent passes with a shared dictionary](pass_search/README.md) | [pass_search.py](pass_search/pass_search.py) |
| [A signed register with a physical exit](phase_memory/README.md) | [phase_memory.py](phase_memory/phase_memory.py) |
| [Stationary detectors for polynomial tests and conditional chains](polynomial_latch/README.md) | [polynomial_latch.py](polynomial_latch/polynomial_latch.py) |
| [A Rule 30 verifier for integer polynomials](polynomials/README.md) | [polynomial.py](polynomials/polynomial.py) |
| [A NAND write selects a distant cell](port_remote/README.md) | [port_remote.py](port_remote/port_remote.py) |
| [A recurring gate on a growing word](port_write/README.md) | [port_write.py](port_write/port_write.py) |
| [Repeating logic gates in a 48-cell patch](programmable/README.md) | [programmable.py](programmable/programmable.py) |
| [A target gated by any number of raw switches](pulses/README.md) | [pulse_chain.py](pulses/pulse_chain.py) · [pulses.py](pulses/pulses.py) |
| [A moving NOR chain selects one of two stored bits](radial_mux/README.md) | [radial_mux.py](radial_mux/radial_mux.py) |
| [A single moving cell reads a whole register](ray_listen/README.md) | [ray_listen.py](ray_listen/ray_listen.py) |
| [A gate that feeds itself and writes a second register](recurrent/README.md) | [recurrent.py](recurrent/recurrent.py) · [recurrent_flow.py](recurrent/recurrent_flow.py) |
| [A growing archive of gates that can run again](recurrent_program/README.md) | [recurrent_direct.py](recurrent_program/recurrent_direct.py) · [recurrent_program.py](recurrent_program/recurrent_program.py) |
| [Running a Boolean program in Rule 30](register/README.md) | [register.py](register/register.py) |
| [Parallel receivers for archived writes](reread/README.md) | [recurrent_reread.py](reread/recurrent_reread.py) |
| [Both data cells survive to the next read](retained/README.md) | [retained.py](retained/retained.py) |
| [Repeated round trips and a physical NAND](return_loops/README.md) | [reflect_loop.py](return_loops/reflect_loop.py) |
| [Two writes on the same pair of rays](rewritten_tape/README.md) | [rewritten_tape.py](rewritten_tape/rewritten_tape.py) |
| [A bit moving to the right at speed 1/10](right_memory/README.md) | [right_memory.py](right_memory/right_memory.py) |
| [Growing spatial periods and programmable scans](ring_scan/README.md) | [ring_scan.py](ring_scan/ring_scan.py) |
| [A written bit chooses a second destination 6,355 ticks later](rotating_loop/README.md) | [rotating_loop.py](rotating_loop/rotating_loop.py) |
| [A rightward bit that turns, returns and rings a stationary alarm](round_trip/README.md) | [round_trip.py](round_trip/round_trip.py) |
| [A pass through independently loaded pairs](routed_tape/README.md) | [routed_tape.py](routed_tape/routed_tape.py) |
| [One register writes into another](routed_writes/README.md) | [routed_writes.py](routed_writes/routed_writes.py) |
| [Reversible packet operations](routing/README.md) | [routing.py](routing/routing.py) |
| [Three raw inputs for the reversible router](routing_load/README.md) | [routing_load.py](routing_load/routing_load.py) |
| [Finite Rule 30 dynamics and a queue example](rule30/README.md) | [rule30.py](rule30/rule30.py) |
| [A single defect carries through infinitely many register sites](ruler/README.md) | [ruler.py](ruler/ruler.py) |
| [A write returns to a different gate](ruler_return/README.md) | [ruler_return.py](ruler_return/ruler_return.py) |
| [Two arbitrary Boolean gates at one site](scanner_chain/README.md) | [scanner_chain.py](scanner_chain/scanner_chain.py) |
| [Choose the first twelve scanner outputs](scanner_search/README.md) | [scanner_search.py](scanner_search/scanner_search.py) |
| [Synthesizing a code for cyclic tag traces](search/README.md) | [search.py](search/search.py) |
| [Computed addressing in 45 cells](selective/README.md) | [selective.py](selective/selective.py) |
| [A stationary alarm driven by an evolving right half-row](sensor_orbit/README.md) | [sensor_orbit.py](sensor_orbit/sensor_orbit.py) |
| [Programming the rescan controller](sensor_synth/README.md) | [sensor_synth.py](sensor_synth/sensor_synth.py) |
| [An eight-cell sequencer](sequencer/README.md) | [sequencer.py](sequencer/sequencer.py) |
| [Boolean formulas with recurring answers](seven/README.md) | [seven.py](seven/seven.py) |
| [Testing a five-cell alarm](silence/README.md) | [silence.py](silence/silence.py) |
| [How much history must a Rule 110 packet carry?](simulation110_capacity/README.md) | [simulation110_capacity.py](simulation110_capacity/simulation110_capacity.py) |
| [A nonregular marked tag language with a fixed Rule 30 alarm](sparse_tag/README.md) | [sparse_tag.py](sparse_tag/sparse_tag.py) · [sparse_tag_direct.py](sparse_tag/sparse_tag_direct.py) |
| [A nonregular tag language with a stationary alarm and a passive frame reader](sparse_tag_frames/README.md) | [sparse_tag_frames.py](sparse_tag_frames/sparse_tag_frames.py) |
| [Reading the alarm's own inputs](sparse_tag_shared/README.md) | [sparse_tag_shared.py](sparse_tag_shared/sparse_tag_shared.py) |
| [How much data can two clock traces hide?](station_capacity/README.md) | — |
| [A growing scan and a command read back by a moving register](sweep/README.md) | [sweep.py](sweep/sweep.py) |
| [A conditional write that controls the next read](switch_chain/README.md) | [switch_chain.py](switch_chain/switch_chain.py) |
| [A zero branch at every height](tapped/README.md) | [interleave.py](tapped/interleave.py) · [tapped.py](tapped/tapped.py) |
| [Recurrent selective writes with literal data](tapped_flow/README.md) | [tapped_flow.py](tapped_flow/tapped_flow.py) |
| [A borrow chooses a write, a reread and a later decision](tapped_mux/README.md) | [tapped_chain.py](tapped_mux/tapped_chain.py) · [tapped_mux.py](tapped_mux/tapped_mux.py) · [tapped_select.py](tapped_mux/tapped_select.py) |
| [An ordinary write followed by one physical change](tapped_single/README.md) | — |
| [A computed bit chooses where to write](target_switch/README.md) | [target_switch.py](target_switch/target_switch.py) |
| [A recurring NOR on the edge of a growing word](tide/README.md) | [tide.py](tide/tide.py) |
| [A repeatedly writable port at site 33](tide_register/README.md) | [tide_register.py](tide_register/tide_register.py) |
| [Repeating a request over a lossy stationary port](tide_register_loss/README.md) | [tide_register_loss.py](tide_register_loss/tide_register_loss.py) |
| [A stationary 22-tick clock hears three generated heads](tide_watch/README.md) | [tide_watch.py](tide_watch/tide_watch.py) |
| [From state visits to arbitrary register actions](transitivity/README.md) | [transit.py](transitivity/transit.py) |
| [A moving address writes an option before the read](traveling_dispatch/README.md) | [front_dispatch.py](traveling_dispatch/front_dispatch.py) · [front_dispatch_certificate.py](traveling_dispatch/front_dispatch_certificate.py) |
| [A traveling NAND writes into fresh cells](traveling_nand/README.md) | [front.py](traveling_nand/front.py) · [front_certificate.py](traveling_nand/front_certificate.py) |
| [A traveling chain of NOR gates](traveling_nor/README.md) | [front_nor.py](traveling_nor/front_nor.py) · [front_nor_certificate.py](traveling_nor/front_nor_certificate.py) |
| [Two traveling registers](traveling_pair/README.md) | [front_pair.py](traveling_pair/front_pair.py) · [front_pair_certificate.py](traveling_pair/front_pair_certificate.py) |
| [A moving trit starts a stationary alarm](trit_latch/README.md) | [trit_latch.py](trit_latch/trit_latch.py) |
| [Two decrements on the same digits](twice/README.md) | [twice.py](twice/twice.py) |
| [Three writes to one comparison address](twin/README.md) | [twin.py](twin/twin.py) |
| [A physical NAND result feeds the next gate](twin_nand/README.md) | [recurrent_twin.py](twin_nand/recurrent_twin.py) |
| [One gate writes the next command](twin_relay/README.md) | [twin_relay.py](twin_relay/twin_relay.py) |
| [Five hidden bits in a Rule 30 packet reader](wake/README.md) | [wake.py](wake/wake.py) |
| [A growing word with a continuously enabled stop test](watched/README.md) | [watched.py](watched/watched.py) |
| [A computed result reaches unboundedly many new addresses](wave_archive/README.md) | [wave_archive.py](wave_archive/wave_archive.py) |
| [A stored selector chooses the time of the next write](wave_tape/README.md) | [wave_tape.py](wave_tape/wave_tape.py) |
| [Counting by changing the time an instruction takes](weighted/README.md) | [weighted.py](weighted/weighted.py) |
| [A scheduled zero test with a usable result](zero/README.md) | [zero_test.py](zero/zero_test.py) |
