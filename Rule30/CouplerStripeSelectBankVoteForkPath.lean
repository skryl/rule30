import Rule30.CouplerStripeSelectBankVoteForkNear

/-! The result passes through a real two-handoff gate.
At the second short gate the controls are one and zero, so its
returned target preserves the selector. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Path (x : Row) (n : Nat) (c : Bool) : Prop where
  start : Triple.Mark (right x (first n))
  firstGate : Triple.Operation x (first n) c false true
  secondStart : Triple.Mark (right x (relay n))
  secondGate : Triple.Operation x (relay n) c true false
  history : History x n c
  launch : Depth.Launch (right x (ask n))
  address : Depth.Scan (right x (ask n)) true 4 true ↔ right x (turn n+7) (-7)=true

variable {k : Nat} {i : Int} (l : 5≤k)
include l

theorem live (c v : Bool) (u : i+1<31) (t : Nat) : Flow.Live (row k c v) i t := by
  have h := finite l c v
  obtain ⟨m,e⟩ := Flow.patchEdge (by decide) h
  exact Flow.live (Flow.inherits (Flow.beacon true) (Flow.outside h) (by decide)) u e t

theorem path (c v : Bool) (n : Nat) : Path (row k c v) n c := by
  have h := ready l c v
  have r := history h n
  refine ⟨(Triple.exactMark h _).mpr ?_,Triple.operation (live (i:= -5) l c v (by decide) _) (init h n),
    (Triple.exactMark h _).mpr ?_,Triple.operation (live (i:= -5) l c v (by decide) _) (pass h n),
    r,Triple.launchAgain (atAsk h n),?_⟩
  · unfold first;omega
  · unfold relay;omega
  rw [selected h,r.pulse,r.written]

end Rule30.WriteChain.Select.Bank.Vote.Fork
