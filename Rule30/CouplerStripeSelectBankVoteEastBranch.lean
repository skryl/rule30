import Rule30.CouplerStripeSelectBankVoteEastDecision

/-! The same two fixed signs govern an actual advancing
step and every finite western test at that step. The source and
its first transfer both finish before the receiver starts. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Branch (x : Row) (s k : Nat) (a p q : Bool) (r : Nat) (b : Bool) : Prop where
  source : Link x s k a
  ordered : Rise.start s k a<Rise.follow x s k a ∧ Rise.follow x s k a<s+s
  next : Link x (s+s) r b
  moves : k<r
  decision : Rise.test x (s+s) k=Rise.signal x s k a p q
  selects : r=k+1 ↔ Rise.signal x s k a p q=true
  operation : Rise.target x (s+s+1) k=(Rise.target x (s+s) k ^^ Rise.signal x s k a p q)
  delivers : r=k+1 → Rise.first x (s+s) r b=Rise.target x (s+s+1) k

def Supports (x : Row) (s k : Nat) (a p q : Bool) := ∀y n,Patch x y k n →
  ∃r b,Branch y s k a p q r b

variable {x y : Row} {j k n r u s : Nat} {a b c p q : Bool}

theorem advancing (h : Seed x j) (f : Visit x s k a) (g : Visit x (s+s) r b)
    (l : k<r) : ∃p q,Supports x s k a p q := by
  obtain ⟨p,q,z⟩ := signs x s k a
  refine ⟨p,q,?_⟩
  intro y n w
  have e := z y n w
  have v := kept h f (Flow.outside w)
  obtain ⟨u,c,t⟩ := later h f w
  obtain ⟨m,d⟩ := candidate g l w t
  refine ⟨u,c,v,time v (budget h f),t,m,e,by rw [d,e],by rw [Rise.instant,e],?_⟩
  intro b
  have b' := d.mp b
  subst u
  exact applied t b'

theorem actual (h : Seed x j) (g : Visit x (s+s) r b)
    (u : Supports x s k a p q) : Branch x s k a p q r b := by
  obtain ⟨m,c,t⟩ := u _ _ (original x k)
  obtain ⟨rfl,rfl⟩ := unique (launch h g).scan t.next.scan
  exact t

end Rule30.WriteChain.Select.Bank.Vote.East
