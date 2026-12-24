import Rule30.CouplerStripeSelectBankVoteEastLink

/-! The easternmost high supplies the beacon for all
later transfers. The first two measured cells are the actual
first two outputs of that infinite chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Chain (x : Row) (j : Nat) (i : Int) (t : Nat) : Prop where
  issued : ∀n : Nat,Flow.Transfer x (Flow.site i n) (Flow.date x j i t n) (Flow.pause x j i t n)
  handoff : ∀n : Nat,Flow.output x j i t (n+1)=(Flow.operand x j i t n ^^ Flow.output x j i t n)
  branch : ∀n : Nat,Flow.pause x j i t (n+1)=0 ↔ Flow.output x j i t n=Flow.phase x j i t n
  path : ∀n : Nat,Flow.cursor x i t (Flow.date x j i t n-t)=Flow.site i n
  delays : ∀n : Nat,∃u : Nat,n≤u ∧ 0<Flow.pause x j i t u
  moves : ∀r : Nat,∃v : Nat,i+↑t+↑r≤Flow.position x i t v

structure Continues (x : Row) (j s k : Nat) (a : Bool) : Prop where
  first : Flow.output x j (Depth.slot k) (Rise.start s k a) 0=Rise.first x s k a
  second : Flow.output x j (Depth.slot k) (Rise.start s k a) 1=Rise.second x s k a
  chain : Chain x j (Depth.slot k) (Rise.start s k a)

variable {x : Row} {j s k : Nat} {a : Bool} {i m : Int}

theorem proceeds (h : Flow.Beacon x j) (l : i+1<↑j) (e : Flow.Edge x m) (t : Nat) :
    Chain x j i t :=
  ⟨Flow.issued h l t,Flow.cnot h l t,Flow.choice h l t,Flow.tracks h l t,
    Flow.moreWaits h l e t,Flow.escapes e i t⟩

theorem continues (h : Seed x j) (f : Link x s k a) : Continues x j s k a := by
  have q : Depth.slot k+1<↑j := by have := h.size;have := Flow.negative k;omega
  have v := proceeds (beacon h) q (edge h) (Rise.start s k a)
  refine ⟨rfl,?_,v⟩
  rw [v.handoff 0,f.output,Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East
