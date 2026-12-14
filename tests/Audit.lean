import Rule30

open Rule30

#print axioms Rightmost.after
#print axioms localized_glider_speed
#print axioms block_no_erasure
#print axioms LiteralQueue.no_fixed_time_append
#print axioms Cascade.prefix_hit_iff
#print axioms Cascade.periodic_prefix_hit_iff
#print axioms CTS.Certificate.correct
#print axioms Reader.correct
#print axioms Stream.stream
#print axioms Latch.head
#print axioms Latch.correct

def exampleProgram : CTS.Program := ⟨2, by decide, fun i => if i.val = 0 then [true, true] else []⟩

example : (CTS.next (CTS.initial exampleProgram [true, false])).tape =
    [false, true, true] := by decide
example : (iterateSource CTS.next (CTS.initial exampleProgram [true]) 2).tape =
    [true] := by decide
example : (iterateSource CTS.next (CTS.initial exampleProgram [true]) 2).phase.val =
    0 := by decide
example : (CTS.next (CTS.initial exampleProgram [])).tape = [] := by decide
#print axioms Latch.observe

#print axioms Rule30.Plan.Pinned.nine
#print axioms Rule30.Plan.Pinned.stream_bound
#print axioms Rule30.Plan.Pinned.pin_of_alternating
#print axioms Rule30.Plan.Pinned.eight_not_enough
#print axioms Rule30.Plan.Pinned.alternating_bound
#print axioms Rule30.Plan.Target.size
#print axioms Rule30.Plan.Target.pass_spec
#print axioms Rule30.Plan.Target.reach_iff
#print axioms Rule30.Plan.Target.Construction.unique
#print axioms Rule30.Plan.Target.Construction.checkpoints
#print axioms Rule30.Plan.Target.Construction.correct
#print axioms Rule30.Plan.Target.Windows.toConstruction
#print axioms Rule30.Plan.Planes.exhaustive
#print axioms Rule30.Plan.Planes.ev_sound
#print axioms Rule30.Plan.TwoBit.impossible
#print axioms Rule30.Plan.TwoBit.no_dictionary
#print axioms Rule30.Plan.Growth.behavior
#print axioms Rule30.Plan.Growth.memory
#print axioms Rule30.Plan.Growth.growth
#print axioms Rule30.Plan.Boundary.summarize_slice
#print axioms Rule30.Plan.Boundary.shorten
#print axioms Rule30.Plan.Boundary.extend_complete
#print axioms Rule30.Plan.Boundary.force
#print axioms Rule30.Plan.Boundary.pass_window
#print axioms Rule30.Plan.Pinned.alternating_freeze
#print axioms Rule30.Plan.Quiet.silent
#print axioms Rule30.Plan.Quiet.late
#print axioms Rule30.Plan.Quiet.no_alarm
#print axioms Rule30.Plan.Quiet.common_block
#print axioms Rule30.Plan.Quiet.indistinguishable
#print axioms Rule30.Plan.Quiet.no_alternating
#print axioms Rule30.Plan.Quiet.leading_one
#print axioms Rule30.Plan.Packed.record_bit
#print axioms Rule30.Plan.Packed.coverage_sound
#print axioms Rule30.Plan.Packed.batch_tracks
#print axioms Rule30.Plan.Packed.check_sound
#print axioms Rule30.Plan.Packed.checked
#print axioms Rule30.Plan.Header.silent
#print axioms Rule30.Plan.Header.covers
#print axioms Rule30.Plan.Header.impossible
#print axioms Rule30.Plan.Header.no_construction
#print axioms Rule30.Plan.ShortAlarm.advance
#print axioms Rule30.Plan.ShortAlarm.stripe
#print axioms Rule30.Plan.ShortAlarm.blank
#print axioms Rule30.Plan.ShortAlarm.eleven
#print axioms Rule30.Plan.ShortAlarm.bounded
#print axioms Rule30.Plan.Probe.within_iff
#print axioms Rule30.Plan.Probe.correct
#print axioms Rule30.Plan.Recurrence.returns_iff
#print axioms Rule30.Plan.Recurrence.finite_seed
#print axioms Rule30.Wire.Tiling.shift
#print axioms Rule30.Wire.Carries.shift
#print axioms Rule30.Wire.travel
#print axioms Rule30.Wire.Carries.clock
#print axioms Rule30.Wire.Carries.detect
#print axioms Rule30.Wire.carries
#print axioms Rule30.Wire.unique
#print axioms Rule30.Wire.observe
#print axioms Rule30.Wire.tape
#print axioms Rule30.Wire.end_time
#print axioms Rule30.Wire.periodic
#print axioms Rule30.Wire.bounded
#print axioms Rule30.Carrier.cycle
#print axioms Rule30.Carrier.signal
#print axioms Rule30.Carrier.send
#print axioms Rule30.Carrier.sample_eq
#print axioms Rule30.Carrier.Gate.and
#print axioms Rule30.Carrier.Gate.nand
#print axioms Rule30.Carrier.prepared
#print axioms Rule30.Clock.Root.no_return
#print axioms Rule30.Clock.Root.clocks
#print axioms Rule30.Clock.Tap.guard
#print axioms Rule30.Clock.Tap.before
#print axioms Rule30.Counter.read_eq
#print axioms Rule30.Counter.clock
#print axioms Rule30.Counter.scan
#print axioms Rule30.Fanout.stored
#print axioms Rule30.Fanout.copies
#print axioms Rule30.Fanout.bits
#print axioms Rule30.Fanout.separate
#print axioms Rule30.Fanout.append
#print axioms Rule30.Fanout.closed
#print axioms Rule30.Fanout.compose
#print axioms Rule30.Fanout.recoverLeft
#print axioms Rule30.Fanout.recoverRight
#print axioms Rule30.Clock.Tap.found
#print axioms Rule30.Carrier.Gate.buffer
#print axioms Rule30.Toffoli.twice
#print axioms Rule30.Toffoli.Word.gate
#print axioms Rule30.Toffoli.Word.restore
#print axioms Rule30.Toffoli.periodic
#print axioms Rule30.Commands.restore
#print axioms Rule30.Commands.split
#print axioms Rule30.Commands.hold
#print axioms Rule30.Commands.emit_eq
#print axioms Rule30.Commands.assembly_left
#print axioms Rule30.Commands.assembly_right
#print axioms Rule30.Commands.scan
#print axioms Rule30.Commands.output
#print axioms Rule30.Register.Ready.run
#print axioms Rule30.Register.table
#print axioms Rule30.Register.Ready.gate
#print axioms Rule30.Register.computer
#print axioms Rule30.Nand.checkpoint
#print axioms Rule30.Nand.read
#print axioms Rule30.Nand.handoff
#print axioms Rule30.Nand.output
#print axioms Rule30.Register.Power.short
#print axioms Rule30.Register.Power.distinct
#print axioms Rule30.Register.Power.normal
#print axioms Rule30.Register.Power.sixth
#print axioms Rule30.Register.Power.no_mod_three
#print axioms Rule30.Register.Power.mod_four
#print axioms Rule30.Register.Serial.read_eq
#print axioms Rule30.Register.Serial.transcript_eq
#print axioms Rule30.Register.Serial.schedule
#print axioms Rule30.Register.Serial.all_gates
#print axioms Rule30.Register.Serial.message
