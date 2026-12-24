import Rule30.CouplerStripeSelectBankVoteFlowProgram

/-! Both gate operands at any chosen time are independently
programmable with just the two corresponding initial bits. All
four cases use the same eastern continuation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

theorem setOne (x : Row) (i : Int) (t : Nat) (b : Bool) :
    ∃y : Row,(∀r : Int,r≠i → y r=x r) ∧ right y t i=b := by
  by_cases e : right x t i=b
  · exact ⟨x,fun _ _ => rfl,e⟩
  refine ⟨change x i,?_,?_⟩
  · intro r h
    rw [change,if_neg h]
  have f := Switch.Register.flip (eastern x i) t
  rw [oppositeAt] at f
  exact (show ∀a b c d : Bool,(a ^^ c)=(!d ^^ d) → c≠b → a=b by decide) _ _ _ _ f e

theorem setTwo (x : Row) (i : Int) (t : Nat) (a b : Bool) :
    ∃y : Row,Patch y x i 2 ∧ right y t (i-1)=a ∧ right y t i=b := by
  obtain ⟨w,r,h⟩ := setOne x i t b
  obtain ⟨y,u,g⟩ := setOne w (i-1) t a
  have s : Shared i y w := fun k l => u k (by omega)
  refine ⟨y,?_,g,(s.after t i (Int.le_refl _)).trans h⟩
  intro k l
  unfold site at l
  exact (u k (by omega)).trans (r k (by omega))

variable {x : Row} {i j : Int}

theorem trial (h : Beacon x j) (l : i+1<j) (t : Nat) (a b : Bool) :
    ∃y,Patch y x i 2 ∧ operand y j i t 0=a ∧ output y j i t 0=b ∧
      output y j i t 1=(a ^^ b) ∧ (pause y j i t 1=0 ↔ b=phase x j i t 0) := by
  obtain ⟨y,p,w,z⟩ := setTwo x i t a b
  have v := inherits h (outside p) (by omega)
  have u : operand y j i t 0=a := by simpa [operand,date,site] using w
  have f : output y j i t 0=b := by simpa [output,date,site] using z
  refine ⟨y,p,u,f,?_,?_⟩
  · rw [cnot v l t 0,u,f]
  rw [choice v l t 0,f,equalPhase (outside p) _ _ _ (by unfold site;omega)]

end Rule30.WriteChain.Select.Bank.Vote.Flow
