import Rule30.CouplerStripeFlowMergeFinite

/-! Equality at one entrance gives the same physical position at every
later tick and identical input pairs and waiting times at every later
transfer. The cursor reads a single guard, including on the shared path. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {j i : Int} {n t u v : Nat}

theorem Together.gates (p : Together x j i t u n) (l : t≤v) (r : v≤u) (m : Nat) :
    date x j i v (n+m)=date x j i t (n+m) ∧
    operand x j i v (n+m)=operand x j i t (n+m) ∧
    output x j i v (n+m)=output x j i t (n+m) ∧
    pause x j i v (n+m)=pause x j i t (n+m) := by
  have e := p.later m v l r
  unfold operand output pause
  rw [e]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Together.physical (p : Together x j i t u n) (h : Beacon x j) (b : i+1<j)
    (l : t≤v) (r : v≤u) (m : Nat) :
    let a := date x j i t n
    position x i v (a-v+m)=position x i t (a-t+m) := by
  dsimp only
  have d := afterStart x j i v n
  have e := p v l r
  rw [e] at d
  induction m with
  | zero =>
    have f := tracks h b v n
    rw [e] at f
    rw [Nat.add_zero,Nat.add_zero,position,position,f,tracks h b t n,
      Nat.add_sub_of_le d,Nat.add_sub_of_le (afterStart x j i t n)]
  | succ m ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,localStep,localStep x i t,ih,
      show v+(date x j i t n-v+m)=t+(date x j i t n-t+m) by omega]

theorem Together.meet (p : Together x j i t u n) (h : Beacon x j) (b : i+1<j)
    (l : t≤v) (r : v≤u) :
    let a := date x j i t n
    v≤a ∧ position x i v (a-v)=site i n+↑a := by
  have d := afterStart x j i v n
  have f := tracks h b v n
  rw [p v l r] at f d
  exact ⟨d,by rw [position,f,Nat.add_sub_of_le d]⟩

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
