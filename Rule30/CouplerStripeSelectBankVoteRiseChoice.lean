import Rule30.CouplerStripeSelectBankVoteRiseOrder

/-! The two candidate cells are the actual inputs to
an OR-controlled write one tick later. Their OR also decides
whether this scan selects that very target. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {m k j t : Nat} {b : Bool}

theorem instant (x : Row) (t k : Nat) :
    target x (t+1) k=(target x t k ^^ test x t k) := by
  unfold target test primary secondary
  rw [Switch.Register.advance,show Depth.slot k-2+1=Depth.slot k-1 by omega,
    show Depth.slot k-2+2=Depth.slot k by omega,Bool.or_comm]

theorem candidate (o : Open x m k)
    (g : Depth.Gap (right x (pulse (m+1))) j b) :
    k<j ∧ (j=k+1 ↔ test x (pulse (m+1)) k=true) := by
  have l := g.size
  have e := Depth.nearSpot j b
  have y := g.mark
  have u : k<j := by
    by_cases h : k<j
    · exact h
    rw [o _ (by unfold Depth.slot;omega),Depth.origin _ _ (by omega)] at y
    contradiction
  refine ⟨u,?_⟩
  unfold test primary secondary
  constructor
  · intro h
    subst j
    cases b
    · rw [show Depth.slot k-1=Depth.spot (k+1) false by
        simp [Depth.slot,Depth.spot];omega,y,Bool.or_true]
    rw [show Depth.slot k=Depth.spot (k+1) true by
      simp [Depth.slot,Depth.spot];omega,y,Bool.true_or]
  intro h
  by_cases z : j=k+1
  · exact z
  rw [g.clear _ (by unfold Depth.slot;omega) (by unfold Depth.slot;omega),
    g.clear _ (by unfold Depth.slot;omega) (by unfold Depth.slot;omega)] at h
  contradiction

theorem applied (h : Flow.Link x t (k+1) true b) (p : test x t k=true) :
    first x t (k+1) b=target x (t+1) k := by
  rw [instant,p]
  have e := h.reply
  have g : Depth.data (right x t) (k+1)=target x t k := by
    rw [Depth.data,target,show Depth.slot (k+1)=Depth.slot k-2 by unfold Depth.slot;omega]
  rw [g] at e
  exact e

end Rule30.WriteChain.Select.Bank.Vote.Rise
