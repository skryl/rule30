import Rule30.CouplerStripeSelectBankVoteForkInput
import Rule30.CouplerStripeSelectBankVoteForkTime

/-! All sufficiently high period witnesses for unbounded
memory are among the decision points. No witness dates are needed
to trigger the underlying physical scans. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def index (m n : Nat) := 2^m+4*2^m*n-1

theorem period (m : Nat) : Depth.period (m+1)=16384*2^m := by
  rw [Depth.period,Nat.pow_succ]
  omega

theorem day (m n : Nat) : ask (index m n)=Depth.date (m+1) n := by
  have h : 0<2^m := Nat.pow_pos (by decide)
  rw [ask,index,Depth.date,period]
  simp only [Nat.mul_assoc]
  omega

theorem increasing (m n : Nat) : index m n<index m (n+1) := by
  have h := Depth.laterDate (m+1) n
  rw [←day,←day,ask,ask] at h
  omega

theorem large (r : Nat) :
    ∃m k a,r<k ∧ 5≤k ∧ k≤Depth.period (m+1) ∧ Depth.Gap (Depth.field true (m+1)) k a := by
  obtain ⟨k,a,h,l,g⟩ := Depth.large true (r+2)
  rw [show 2*(r+2)=(2*r+3)+1 by omega] at l g
  exact ⟨2*r+3,k,a,by omega,by omega,l,g⟩

end Rule30.WriteChain.Select.Bank.Vote.Fork
