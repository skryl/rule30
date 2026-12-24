import Rule30.CouplerStripeSelectBankVoteRiseRepeat
import Rule30.CouplerStripeSelectBankVoteRiseUse

/-! All selected dates on one fixed row form a
single sequence of linked receives and writes. A slot can repeat
once between two strictly advancing steps. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Step (m k : Nat) (a : Bool) (j : Nat) (b : Bool) :=
  (∃p q,Supports m k a p q ∧ Branch (Depth.base true) m k a p q j b) ∨
  (k=j ∧ a=true ∧ b=false ∧ ∃p,∀x n,Patch x k n → Repeat x m k p)

variable {m k j : Nat} {a b : Bool}

theorem step (h : At m k a) (g : At (m+1) j b) : Step m k a j b := by
  rcases order h g with l|⟨rfl,rfl,rfl⟩
  · obtain ⟨p,q,u⟩ := advancing h g l
    exact Or.inl ⟨p,q,u,again g u⟩
  exact Or.inr ⟨rfl,rfl,rfl,retained h g⟩

theorem path (m : Nat) :
    ∃k j r a b c,At m k a ∧ At (m+1) j b ∧ At (m+2) r c ∧ k<r ∧
      Sent (Depth.base true) m k a ∧ Step m k a j b ∧ Step (m+1) j b r c := by
  obtain ⟨k,a,h⟩ := existsAt m
  obtain ⟨j,b,g⟩ := existsAt (m+1)
  obtain ⟨r,c,f⟩ := existsAt (m+2)
  exact ⟨k,j,r,a,b,c,h,g,f,advances h g f,sent h (original k 0),step h g,step g f⟩

theorem large (u : Nat) :
    ∃m k a j b,u<k ∧ At m k a ∧ At (m+1) j b ∧ k<j := by
  obtain ⟨m,k,a,v,l,_,g⟩ := Pivot.large u
  have h : At m k a := ⟨l,g⟩
  obtain ⟨j,b,f⟩ := existsAt (m+1)
  rcases order h f with d|⟨d,_,_⟩
  · exact ⟨m,k,a,j,b,v,h,f,d⟩
  obtain ⟨r,c,z⟩ := existsAt (m+2)
  have z' := advances h f z
  exact ⟨m+1,j,b,r,c,by omega,f,z,by omega⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise
