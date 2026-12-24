import Rule30.CouplerStripeSelectBankVoteRiseBranch

/-! The same two-output channel repeats with the
same input signs at every advancing rank. Each shift is an
actual later frame of the original orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def span (m : Nat) := 32*pulse m

theorem grows (m n : Nat) : span m*n<span m*(n+1) := by
  have g : 0<pulse m := Depth.positive _
  rw [Nat.mul_succ,span]
  omega

variable {m k n : Nat} {x : Row} {a : Bool}

theorem cycle (h : At m k a) (f : Patch x k n) :
    Switch.Register.Cycle x (Depth.slot k-2) (span m) := by
  have u := Flow.outside f
  have y : Switch.Register.Cycle x (Depth.slot k+1) (4*pulse m) := by
    intro i l
    exact (u.after _ _ l).trans (((Depth.alignment h.2) i l).trans (u i l).symm)
  have b := y.extend 3
  rw [show Depth.slot k+1-↑(3:Nat)=Depth.slot k-2 by omega,
    show 4*pulse m*2^3=span m by unfold span;omega] at b
  exact b

theorem patch (h : At m k a) (f : Patch x k n) (r : Nat) :
    ∃j,Patch (right x (span m*r)) k j := by
  obtain ⟨i,g⟩ := (input h.1 f).edge
  let t := span m*r
  let j := (Depth.slot k-i+2*↑t+1).toNat
  refine ⟨j,?_⟩
  intro z l
  rcases l with l|l
  · have b : z+↑t<i-↑t := by unfold Flow.site at l;unfold j at l;omega
    have p := Flow.negative k
    rw [Depth.origin _ _ (by unfold Flow.site at l;omega)]
    unfold right
    exact (Flow.edge g t).2 _ b
  exact ((cycle h f).times r _ (by omega)).trans (f _ (Or.inr l))

theorem unchanged (h : At m k a) (f : Patch x k n) (r : Nat) :
    let y := right x (span m*r)
    first y (pulse m) k a=first x (pulse m) k a ∧
    second y (pulse m) k a=second x (pulse m) k a ∧
    target y (pulse (m+1)) k=target x (pulse (m+1)) k := by
  have e := (cycle h f).times r
  exact ⟨Flow.equalOutput e _ _ _ (by unfold Flow.site;omega),
    Flow.equalOutput e _ _ _ (by unfold Flow.site;omega),
    e.after _ _ (Int.le_refl _)⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise
