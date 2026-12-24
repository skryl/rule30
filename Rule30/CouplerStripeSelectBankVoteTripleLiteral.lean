import Rule30.CouplerStripeSelectBankVoteTripleOpen
import Rule30.CouplerStripeSelectBankVoteTriplePair

/-! The same guard-following cursor performs the two transfers
and identifies completion without access to the controls. The
result is the next source and also steers a later transfer. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Operation (x : Row) (s : Nat) (c a b : Bool) : Prop where
  scan : Depth.Scan (right x s) false 2 true
  previous : right x (s+6) (-5)=(!b)
  opening : Port (right x (s+7)) (-5) c a b
  inputs : Cells (right x (s+7)) c a b
  first : Flow.pause x 31 (-5) (s+6) 0=1
  second : Flow.pause x 31 (-5) (s+6) 1=2*b.toNat
  finish : Flow.date x 31 (-5) (s+6) 2=s+7+Steps b
  final : Cells (right x (s+7+Steps b)) (target c a b) a b
  delivered : Flow.output x 31 (-5) (s+6) 2=target c a b
  used : Flow.output x 31 (-5) (s+6) 3=(Flow.operand x 31 (-5) (s+6) 2 ^^ target c a b)
  control : Flow.pause x 31 (-5) (s+6) 3=0 ↔ target c a b=Flow.phase x 31 (-5) (s+6) 2

variable {x : Row} {c a b : Bool} {s : Nat}

theorem operation (h : Flow.Live x (-5) (s+6)) (g : Packed (right x s) (call c a b)) :
    Operation x s c a b := by
  have j := entry g
  have f : Flow.pause x 31 (-5) (s+6) 0=1 := Flow.same (h.issued 0).toFirst (first g)
  have m : Flow.date x 31 (-5) (s+6) 1=s+8 := by
    rw [Flow.nextDate x _ _ _ 0,f,Flow.endAt,Flow.date]
  have y := (h.issued 1).toFirst
  rw [m] at y
  have z : Flow.pause x 31 (-5) (s+6) 1=2*b.toNat := Flow.same y (next g)
  have v : Flow.date x 31 (-5) (s+6) 2=s+7+Steps b := by
    rw [Flow.nextDate x _ _ _ 1,z,m,Flow.endAt,Steps]
    omega
  have r : Cells (right x (s+7+Steps b)) (target c a b) a b := by
    rw [Switch.Register.add]
    exact restored j
  have d : Flow.output x 31 (-5) (s+6) 2=target c a b := by
    rw [Flow.output,v]
    exact r.1
  refine ⟨short g,?_,j,(pins j).1,f,z,v,r,d,?_,?_⟩
  · rw [Switch.Register.add];exact (precursor g).1
  · rw [h.handoff 2,d]
  rw [h.branch 2,d]

end Rule30.WriteChain.Select.Bank.Vote.Triple
