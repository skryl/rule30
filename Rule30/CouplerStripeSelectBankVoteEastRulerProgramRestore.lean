import Rule30.CouplerStripeSelectBankVoteEastRulerProgramLaunch

/-! The original program cells return between every
pair of readings. Every one of the chosen control decisions
repeats, with its previous answer and relative dates intact. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Executed (x : Row) (w : Nat → Bool) (n t : Nat) : Prop extends Launch x n t where
  restored : Shared (-14) (right x t) x
  bits : ∀i : Nat,i<n → control x n t i=w i
  same : ∀i : Nat,i<n → answer x n t i=answer x n 0 i
  schedule : ∀i : Nat,i≤n+2 → date x n t i=t+date x n 0 i

variable {x : Row} {n s k : Nat} {w : Nat → Bool}

theorem firstWord (a : Holds x w n) (l : k<n) : control x n 0 k=w k := by
  rw [control]
  exact (show ∀d : Nat,∀b : Bool,(d=0 ↔ b=true) → decide (d=0)=b by
    intro d b y;cases b <;> simp at y ⊢ <;> simp [y]) _ _ (a.bits k l)

theorem restored (a : Holds x w n) (c : Clock x s) (m : Nat) :
    Executed x w n (s*m) := by
  have y : Shared (-14) (right x (s*m)) x := c.2.2.times m
  have b : (s*m)%2=0 := by
    have := c.2.1
    rw [Nat.mul_mod,show s%2=0 by omega,Nat.zero_mul,Nat.zero_mod]
  refine ⟨a.toLayout.launch b,y,?_,?_,?_⟩
  · intro i l
    rw [←firstWord a l,control,control]
    have e := Ruler.pause x (high n) (start n) (s*m) 0 (i+1)
    rw [Nat.add_zero,Flow.equalPause (i:=start n) y _ _ _ (by unfold Flow.site start;omega)] at e
    rw [e]
  · intro i l
    have e := Ruler.output x (high n) (start n) (s*m) 0 i
    rw [Nat.add_zero,Flow.equalOutput (i:=start n) y _ _ _ (by unfold Flow.site start;omega)] at e
    exact e
  intro i l
  have e := Ruler.date x (high n) (start n) (s*m) 0 i
  rw [Nat.add_zero,Flow.equalDate (i:=start n) y _ _ _ (by unfold Flow.site start;omega)] at e
  exact e

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
