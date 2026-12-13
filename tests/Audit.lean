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
