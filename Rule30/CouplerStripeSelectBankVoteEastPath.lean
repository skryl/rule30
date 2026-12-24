import Rule30.CouplerStripeSelectBankVoteEastStep
import Rule30.CouplerStripeSelectBankVoteEastChain

/-! Each binary input has its own trajectory with a
sequence of linked visits. Every two steps advance, and the
marker passes any prescribed depth. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def pulse (p m : Nat) := p*2^m

theorem twice (p m : Nat) : pulse p (m+1)=pulse p m+pulse p m := by
  rw [pulse,pulse,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

variable {x : Row} {j k s r i p m : Nat} {a b c : Bool}

theorem atTime (h : Clock x p) (m : Nat) : Clock x (pulse p m) :=
  multiple h _ (Nat.pow_pos (by decide))

theorem depth (h : Seed x j) (u : Clock x p) (v : Visit x (pulse p m) k a) :
    Depth.spot k a< -14-↑m := by
  have e := u.2.2.extend m
  have z := v.gap.mark
  have := Depth.nearSpot k a
  have := v.size
  by_cases l : Depth.spot k a< -14-↑m
  · exact l
  rw [pulse,e _ (by omega),blank h _ (by omega)] at z
  contradiction

theorem advances (h : Seed x j) (u : Visit x s k a)
    (v : Visit x (s+s) r b) (z : Visit x (s+s+(s+s)) i c) : k<i := by
  rcases order h u v with w|⟨w,p,q⟩
  · rcases order h v z with l|⟨l,_,_⟩ <;> omega
  rcases order h v z with l|⟨l,e,_⟩
  · omega
  rw [q] at e
  contradiction

theorem path (h : Seed x j) (u : Clock x p) (m : Nat) :
    let s := pulse p m
    ∃k a r b i c,Visit x s k a ∧ Visit x (s+s) r b ∧ Visit x (s+s+(s+s)) i c ∧
      Depth.spot k a< -14-↑m ∧ k<i ∧ Step x s k a r b ∧ Step x (s+s) r b i c ∧
      Link x s k a ∧ Continues x j s k a := by
  obtain ⟨k,a,f⟩ := visit h (atTime u m)
  obtain ⟨r,b,g⟩ := visit h (atTime u (m+1))
  obtain ⟨i,c,z⟩ := visit h (atTime u (m+2))
  rw [twice] at g
  rw [twice,twice] at z
  exact ⟨k,a,r,b,i,c,f,g,z,depth h u f,advances h f g z,step h f g,
    step h g z,launch h f,continues h (launch h f)⟩

theorem large (h : Seed x j) (u : Clock x p) (n : Nat) :
    ∃m k a r b,n<k ∧ Visit x (pulse p m) k a ∧
      Visit x (pulse p m+pulse p m) r b ∧ k<r := by
  obtain ⟨k,a,r,b,i,c,f,g,z,v,l,_⟩ := path h u (2*n)
  have := Depth.nearSpot k a
  rcases order h f g with w|⟨w,_,_⟩
  · exact ⟨2*n,k,a,r,b,by omega,f,g,w⟩
  refine ⟨2*n+1,r,b,i,c,by omega,?_,?_,by omega⟩
  · rwa [twice]
  rwa [twice]

end Rule30.WriteChain.Select.Bank.Vote.East
