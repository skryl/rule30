import Rule30.CouplerStripeSelectBankVoteFlowEdge
import Rule30.CouplerStripeSelectBankVoteFlowBound

/-! The finite vote row has a western edge and a high eastern
ray. Any finite alteration below the selected address preserves
both conditions, with a possibly earlier western edge. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

theorem rightBorder (p : Bool) (t : Nat) (i : Int) (l : 32≤i) :
    right (Depth.base p) t i=false := by
  induction t generalizing i with
  | zero =>
    rw [Switch.Register.start,Depth.base,Vote.literal,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
  | succ t ih =>
    rw [Switch.Register.advance,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem beacon (p : Bool) : Beacon (Depth.base p) 31 := by
  intro t
  induction t with
  | zero =>
    rw [Switch.Register.start]
    cases p <;> decide
  | succ t ih =>
    rw [Switch.Register.advance,ih,rightBorder _ _ _ (by decide),rightBorder _ _ _ (by decide)]
    rfl

theorem startEdge (p : Bool) : Edge (Depth.base p) 0 := by
  refine ⟨?_,Depth.origin p⟩
  cases p <;> decide

theorem boundedEdge {x : Row} {m : Int} (l : ∀u : Int,u<m → x u=false)
    (n : Nat) (y : x (m+↑n)=true) : ∃r,Edge x r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃u : Nat,u<n ∧ x (m+↑u)=true
    · obtain ⟨u,b,c⟩ := e
      exact ih u b c
    refine ⟨m+↑n,y,?_⟩
    intro i u
    by_cases b : i<m
    · exact l i b
    cases v : x i with
    | false => rfl
    | true =>
      exfalso
      refine e ⟨(i-m).toNat,by omega,?_⟩
      rw [show m+↑(i-m).toNat=i by omega,v]

end Rule30.WriteChain.Select.Bank.Vote.Flow
