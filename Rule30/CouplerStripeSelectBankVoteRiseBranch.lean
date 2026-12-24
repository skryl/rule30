import Rule30.CouplerStripeSelectBankVoteRiseChoice

/-! At an advancing rank the first two computed
answers jointly select the next address by an OR with fixed
input signs. This uniformly covers all finite patches at the
current slot and farther west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Branch (x : Row) (m k : Nat) (a p q : Bool) (j : Nat) (b : Bool) : Prop where
  source : Sent x m k a
  next : Flow.Link x (pulse (m+1)) j true b
  clear : Open x m k
  moves : k<j
  decision : test x (pulse (m+1)) k=signal x (pulse m) k a p q
  selects : j=k+1 ↔ signal x (pulse m) k a p q=true
  operation : target x (pulse (m+1)+1) k=
    (target x (pulse (m+1)) k ^^ signal x (pulse m) k a p q)
  delivers : j=k+1 → first x (pulse (m+1)) j b=target x (pulse (m+1)+1) k

def Supports (m k : Nat) (a p q : Bool) := ∀x n,Patch x k n →
  ∃j b,Branch x m k a p q j b

variable {x : Row} {m k n j r : Nat} {a b p q c : Bool}

theorem branch (h : At m k a) (f : Patch x k n)
    (o : Open x m k) (y : Flow.Link x (pulse (m+1)) j true b)
    (e : test x (pulse (m+1)) k=signal x (pulse m) k a p q) :
    Branch x m k a p q j b := by
  obtain ⟨u,v⟩ := candidate o y.scan.address
  refine ⟨sent h f,y,o,u,e,by rw [v,e],by rw [instant,e],?_⟩
  intro w
  have z := v.mp w
  subst j
  exact applied y z

theorem advancing (h : At m k a) (g : At (m+1) r c) (u : k<r) :
    ∃p q,Supports m k a p q := by
  obtain ⟨p,q,z⟩ := signs (pulse m) (pulse (m+1)) k a
  refine ⟨p,q,?_⟩
  intro x n f
  obtain ⟨j,b,_,y⟩ := atPulse (input h.1 f) (m+1)
  exact ⟨j,b,branch h f (cleared g u f) y (z x n f)⟩

theorem again (g : At (m+1) j b) (u : Supports m k a p q) :
    Branch (Depth.base true) m k a p q j b := by
  obtain ⟨r,c,w⟩ := u _ _ (original k 0)
  obtain ⟨rfl,rfl⟩ := Depth.timeUnique (lifted g (original j 0)).scan w.next.scan
  exact w

end Rule30.WriteChain.Select.Bank.Vote.Rise
