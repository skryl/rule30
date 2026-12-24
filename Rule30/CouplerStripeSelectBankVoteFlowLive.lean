import Rule30.CouplerStripeSelectBankVoteFlowMotion
import Rule30.CouplerStripeSelectBankVoteFlowSeed
import Rule30.CouplerStripeSelectBankVoteFlowTrial

/-! A single neighboring cell steers the cursor through
all the transfers. It needs no knowledge of the address, absolute
time, branch word or arithmetic bound used to prove progress. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Live (x : Row) (i : Int) (t : Nat) : Prop where
  issued : ∀n : Nat,Transfer x (site i n) (date x 31 i t n) (pause x 31 i t n)
  handoff : ∀n : Nat,output x 31 i t (n+1)=(operand x 31 i t n ^^ output x 31 i t n)
  branch : ∀n : Nat,pause x 31 i t (n+1)=0 ↔ output x 31 i t n=phase x 31 i t n
  path : ∀n : Nat,cursor x i t (date x 31 i t n-t)=site i n
  delays : ∀n : Nat,∃u : Nat,n≤u ∧ 0<pause x 31 i t u
  moves : ∀r : Nat,∃v : Nat,i+↑t+↑r≤position x i t v

variable {x y : Row} {p : Bool} {i m : Int} {n : Nat}

theorem live (h : Beacon x 31) (l : i+1<31) (e : Edge x m) (t : Nat) : Live x i t :=
  ⟨issued h l t,cnot h l t,choice h l t,tracks h l t,moreWaits h l e t,escapes e i t⟩

theorem patchEdge (l : i<0) (u : Patch y (Depth.base p) i n) :
    ∃j,Edge y j := by
  have a : (site i n)+↑(-site i n).toNat=0 := by unfold site;omega
  apply boundedEdge (m:=site i n) (n:=(-site i n).toNat)
  · intro j e
    rw [u _ (Or.inl (by omega)),Depth.origin p _ (by unfold site at e;omega)]
  rw [a,u _ (Or.inr l)]
  exact (startEdge p).1

theorem patchLive (l : i<0) (u : Patch y (Depth.base p) i n) (t : Nat) : Live y i t := by
  obtain ⟨j,e⟩ := patchEdge l u
  exact live (inherits (beacon p) (outside u) (by omega)) (by omega) e t

theorem free (p : Bool) (i : Int) (l : i<0) (t : Nat) : Live (Depth.base p) i t :=
  live (beacon p) (by omega) (startEdge p) t

end Rule30.WriteChain.Select.Bank.Vote.Flow
