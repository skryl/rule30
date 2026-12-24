import Rule30.CouplerStripeSelectBankVoteRiseReplay
import Rule30.CouplerStripeSelectBankVoteRisePath

/-! Arbitrarily far along the same path there are
recurring nonlinear selectors. The tests of independent inputs
are separate finite rows. They require just three literal cells
at the current slot and two following sites. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {m k n : Nat} {a p q : Bool}

theorem recurring (h : At m k a) (u : Supports m k a p q) (f : Patch x k n)
    (r : Nat) :
    let y := right x (span m*r)
    ∃j b,Branch y m k a p q j b ∧
      first y (pulse m) k a=first x (pulse m) k a ∧
      second y (pulse m) k a=second x (pulse m) k a ∧
      target y (pulse (m+1)) k=target x (pulse (m+1)) k := by
  obtain ⟨w,g⟩ := patch h f r
  obtain ⟨j,b,z⟩ := u _ _ g
  exact ⟨j,b,z,unchanged h f r⟩

theorem unbounded (r : Nat) :
    ∃m k a j b p q,r<k ∧ At m k a ∧ At (m+1) j b ∧ k<j ∧
      Supports m k a p q ∧ Branch (Depth.base true) m k a p q j b ∧
      (∀v w z,∃x j' b',Case x m k a p q v w z j' b') ∧
      (∀v w,combine v w p q=true →
        ∃x y b',Case x m k a p q v w false (k+1) b' ∧
          Case y m k a p q v w true (k+1) b' ∧
          (∀i : Int,i≠Depth.slot k-2 → x i=y i) ∧
          (Fork.nextWait x (pulse (m+1)) (k+1) b'=0 ↔
            Fork.nextWait y (pulse (m+1)) (k+1) b'≠0)) ∧
      (∀x n,Patch x k n → ∀u : Nat,∃j' b',Branch (right x (span m*u)) m k a p q j' b') := by
  obtain ⟨m,k,a,j,b,l,h,g,v⟩ := large r
  obtain ⟨p,q,w⟩ := advancing h g v
  refine ⟨m,k,a,j,b,p,q,l,h,g,v,w,again g w,truth w,active w,?_⟩
  intro x n f u
  obtain ⟨j',b',z,_⟩ := recurring h w f u
  exact ⟨j',b',z⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise
