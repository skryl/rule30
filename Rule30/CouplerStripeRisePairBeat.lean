import Rule30.CouplerStripeRisePairRound

/-! A returning probe reaches the origin three flight times
after launch. Wait for the first requested beat strictly after that
reply. The shuttle can make arbitrarily many round trips. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def beats (odd : Bool) (v : Nat) := 2*v+(if odd then 1 else 2)

def shift (m : Nat) (odd : Bool) (v : Nat) := 2^m*beats odd v

def ready (m k : Nat) (odd : Bool) (v : Nat) :=
  3*k<tick (shift m odd v)

structure Wait (m k : Nat) (odd : Bool) (v : Nat) : Prop where
  after : ready m k odd v
  first : ∀w,w<v → ¬ready m k odd w

variable {m k v w : Nat} {odd : Bool}

theorem wait (m k : Nat) (odd : Bool) : ∃v,Wait m k odd v := by
  have u : ∃v,ready m k odd v := by
    refine ⟨3*k,?_⟩
    have y : beats odd (3*k)≤shift m odd (3*k) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have z : 3*k<beats odd (3*k) := by unfold beats;split <;> omega
    unfold ready tick
    omega
  obtain ⟨v,h⟩ := u
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases w : ∃j,j<v ∧ ready m k odd j
    · obtain ⟨j,l,r⟩ := w
      exact ih j l r
    exact ⟨v,h,fun j l r => w ⟨j,l,r⟩⟩

theorem Wait.unique (a : Wait m k odd v) (b : Wait m k odd w) : v=w := by
  by_cases h : v<w
  · exact False.elim (b.first _ h a.after)
  by_cases h : w<v
  · exact False.elim (a.first _ h b.after)
  omega

theorem Wait.separate (a : Wait m k odd v) (s : Nat) :
    tick s+3*k<tick (s+shift m odd v) := by
  have z := a.after
  unfold ready tick at z
  unfold tick
  omega

theorem apart (m s v : Nat) : Apart m s (s+shift m true v) := ⟨v,rfl⟩

def resume (m t : Nat) (odd : Bool) (w : Nat) :=
  t+shift m odd w+2^m*2

theorem retain (m t w : Nat) : Apart m t (resume m t true w) := by
  refine ⟨w+1,?_⟩
  rw [resume,unit,shift,show 2*(w+1)+1=beats true w+2 by simp [beats];omega,Nat.mul_add]
  omega

theorem replace (m s v w : Nat) :
    Apart m s (resume m (s+shift m true v) false w) := by
  refine ⟨v+w+2,?_⟩
  rw [resume,unit,shift,shift,
    show 2*(v+w+2)+1=beats true v+beats false w+2 by simp [beats];omega,
    Nat.mul_add,Nat.mul_add]
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
