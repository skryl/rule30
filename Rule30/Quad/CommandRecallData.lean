import Rule30.Quad.CommandRecall

/-!
The following twelve data bits are all true. The thirteenth equals
the chosen record, for either initial input and either issued bit.
-/
namespace Rule30.Quad.Command.Recall

def event (k : Nat) (b : Bool) := 2^k-1+2^k*b.toNat

def checked (d s b : Bool) := Lag.traceBits (load d s b) 13=event 12 b

instance (d s b : Bool) : Decidable (checked d s b) := by unfold checked;infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem t000 : checked false false false := by decide +kernel
private theorem t001 : checked false false true := by decide +kernel
private theorem t010 : checked false true false := by decide +kernel
private theorem t011 : checked false true true := by decide +kernel
private theorem t100 : checked true false false := by decide +kernel
private theorem t101 : checked true false true := by decide +kernel
private theorem t110 : checked true true false := by decide +kernel
private theorem t111 : checked true true true := by decide +kernel

theorem table (d s b : Bool) : Lag.traceBits (load d s b) 13=event 12 b := by
  cases d <;> cases s <;> cases b
  · exact t000
  · exact t001
  · exact t010
  · exact t011
  · exact t100
  · exact t101
  · exact t110
  · exact t111

theorem script : ∀ i : Fin 14, (current R i.val).op=Op.imply := by decide +kernel

end Rule30.Quad.Command.Recall
