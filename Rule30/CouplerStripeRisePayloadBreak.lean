import Rule30.CouplerStripeRisePayloadSlack

/-! A run of two-cell advances cannot outlast the period
at its start. This forces a change in pace above any rank. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m : Nat} {i j : Int}

theorem ends (p : Rank m i) {b : Nat} (h : Margin m i b) :
    ∃n a c,m≤n ∧ n<m+b ∧ Rank n a ∧ Rank (n+1) c ∧ c≠a-2 := by
  induction b generalizing m i with
  | zero =>
    have z := less p h
    omega
  | succ b ih =>
    obtain ⟨j,q⟩ := rank (m+1)
    by_cases w : j=i-2
    · subst j
      have d := shrinks p h
      obtain ⟨n,a,c,l,z,g,u,e⟩ := ih q d
      exact ⟨n,a,c,by omega,by omega,g,u,e⟩
    exact ⟨m,i,j,by omega,by omega,p,q,w⟩

theorem changeOfPace (m : Nat) :
    ∃n a c,m≤n ∧ n<m+Rise.pulse m ∧ Rank n a ∧ Rank (n+1) c ∧ c≠a-2 := by
  obtain ⟨i,p⟩ := rank m
  obtain ⟨n,a,c,l,z,g,u,e⟩ := ends p (first p)
  exact ⟨n,a,c,l,by omega,g,u,e⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
