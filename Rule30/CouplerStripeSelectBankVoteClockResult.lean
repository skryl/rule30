import Rule30.CouplerStripeSelectBankVoteClockWindow
import Rule30.CouplerStripeSelectBankVoteClockScope

/-! A finite spatial test identifies exactly all starts on
the continuously moving frame. Two outputs become the next
operands at its first positive recurrence. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Carrier (ray)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Mark (x : Row) :=
  Select.Match x 4 (tail true) 28 ∨
  Select.Match x 4 (tail false) 28 ∧ lowMark x

variable {x : Row} {p q r : Bool} {t : Nat}

theorem exactMark (h : Prepared x p q r) (t : Nat) :
    Mark (right x t) ↔ t%2048=0 := by
  rw [Mark,suffix h.1,suffix h.1]
  cases r
  · simp only [delay,Bool.false_eq_true,if_false,false_and,false_or,true_and]
    constructor
    · exact fun g => (twoWays h t g.1).mp g.2
    intro e
    have d : t%1024=0 := by omega
    exact ⟨d,(twoWays h t d).mpr e⟩
  simp [delay]

theorem adjacent (h : Prepared x p q r) (m : Mark (right x t)) (u : Nat) (l : 0<u)
    (e : u≤2048) : Mark (right x (t+u)) ↔ u=2048 := by
  rw [exactMark h] at m ⊢
  omega

theorem start (h : Prepared x p q r) (m : Mark (right x t)) :
    Round (right x t) (right x t 1) (right x t 3) r := by
  rw [exactMark h] at m
  have d : t=2048*(t/2048) := by omega
  let k := t/2048
  have g : Active x p q r := ⟨true,h.1,Or.inl rfl⟩
  have b := Vote.round (visits g k)
  rw [show t=2048*k from d]
  change Round (stage x k) (stage x k 1) (stage x k 3) r
  rw [b.entry.1,b.entry.2.1]
  exact b

theorem reuse (h : Prepared x p q r) (m : Mark (right x t)) :
    Mark (right x (t+2048)) ∧
    (∀u : Nat,0<u → u<2048 → ¬ Mark (right x (t+u))) ∧
    right x (t+2048) 1=ray (right x t) 15 31 ∧
    right x (t+2048) 3=ray (right x t) 15 33 := by
  refine ⟨(adjacent h m 2048 (by decide) (by decide)).mpr rfl,?_,?_⟩
  · intro u b l
    rw [adjacent h m u b (by omega)]
    omega
  rw [Switch.Register.add]
  exact (start h m).reused

theorem every (p q r : Bool) (t : Nat) :
    Mark (right (seed p q r) t) ↔ t%2048=0 := exactMark (seedReady p q r) t

end Rule30.WriteChain.Select.Bank.Vote.Clock
