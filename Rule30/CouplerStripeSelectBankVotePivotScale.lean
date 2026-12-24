import Rule30.CouplerStripeSelectBankVotePivotCycle

/-! All the higher recurring records fall on the
second decision of some consecutive pair. The preceding visit
therefore always accesses the near slot. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def index (m n : Nat) := 2^m+4*2^m*n-1

theorem period (m : Nat) : Depth.period (m+4)=131072*2^m := by
  rw [Depth.period,Nat.pow_add,show 2^4=16 by decide]
  omega

theorem day (m n : Nat) : ask (2*index m n+1)=Depth.date (m+4) n := by
  have h : 0<2^m := Nat.pow_pos (by decide)
  rw [ask,index,Depth.date,period]
  simp only [Nat.mul_assoc]
  omega

theorem increasing (m n : Nat) : index m n<index m (n+1) := by
  have h := Depth.laterDate (m+4) n
  rw [←day,←day,ask,ask] at h
  omega

theorem large (r : Nat) :
    ∃m k a,r<k ∧ 8≤k ∧ k≤Depth.period (m+4) ∧ Depth.Gap (Depth.field true (m+4)) k a := by
  obtain ⟨k,a,h,l,g⟩ := Depth.large true (r+5)
  rw [show 2*(r+5)=(2*r+6)+4 by omega] at l g
  exact ⟨2*r+6,k,a,by omega,by omega,l,g⟩

variable {k m : Nat} {a : Bool}

theorem returns (h : 8≤k) (l : k≤Depth.period (m+4))
    (g : Depth.Gap (Depth.field true (m+4)) k a) (v : Bool) :
    Flow.Returns (Depth.load true k v) true (m+4) k a (Depth.label true (m+4) k) := by
  refine Flow.returns (u:=1) (Depth.repeatAt l g (Or.inl (by omega)) (Depth.preserved true k v)) ?_
  intro i u
  rw [Depth.load,if_neg (by unfold Flow.site at u;omega)]

end Rule30.WriteChain.Select.Bank.Vote.Pivot
