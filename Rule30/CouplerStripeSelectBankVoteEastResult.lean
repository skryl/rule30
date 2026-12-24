import Rule30.CouplerStripeSelectBankVoteEastRecord

/-! For every finite binary word, load it east of a
fixed seed between zeros. On that very trajectory the recurring
scans advance indefinitely and use the two-output decision. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Growth (x : Row) (j p : Nat) : Prop where
  seed : Seed x j
  first : Scale x p
  bounded : p≤2^(j+14)
  exact : ∀s k a,Visit x s k a → (Record x s k a ↔ ∃m,s=pulse p m)
  visits : ∀m,let s := pulse p m
    ∃k a r b i c,Visit x s k a ∧ Visit x (s+s) r b ∧ Visit x (s+s+(s+s)) i c ∧
      Depth.spot k a< -14-↑m ∧ k<i ∧ Step x s k a r b ∧ Step x (s+s) r b i c ∧
      Link x s k a ∧ Continues x j s k a
  branches : ∀n,∃s k a p' q r b,n<k ∧ Record x s k a ∧ Record x (s+s) r b ∧
    Supports x s k a p' q ∧ Branch x s k a p' q r b ∧
    ∀v w z,∃y i c,Case x y s k a p' q v w z i c

variable {x : Row} {j p : Nat}

theorem growth (h : Seed x j) (f : Scale x p) : Growth x j p := by
  refine ⟨h,f,f.first _ (scheduled h),fun _ _ _ => exactRecord h f,path h f.clock,?_⟩
  intro n
  obtain ⟨m,k,a,r,b,l,u,v,w⟩ := large h f.clock n
  obtain ⟨p',q,t⟩ := advancing h u v w
  exact ⟨_,k,a,p',q,r,b,l,(exactRecord h f u).mpr ⟨m,rfl⟩,
    (exactRecord h f v).mpr ⟨m+1,(twice p m).symm⟩,t,actual h v t,truth t⟩

theorem unbounded (w : List Bool) :
    ∃p,Growth (encode w) (w.length+32) p ∧
      ∀s : Nat,Clock (encode w) s → ∀i : Nat,∀l : i<w.length,
        right (encode w) s (↑i+32)=w[i] := by
  obtain ⟨p,_,f⟩ := bounded (word w)
  exact ⟨p,growth (word w) f,fun _ c i l => (c.2.2 _ (by omega)).trans (read w i l)⟩

end Rule30.WriteChain.Select.Bank.Vote.East
