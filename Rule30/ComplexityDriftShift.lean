import Rule30.ComplexityDrift
import Rule30.ComplexityBoost

/-!
Choose the next state before subtracting a common number of pulses.
Exactly one unsigned operand in the signed instruction block varies.
-/
namespace Rule30.Complexity.Sweep.Drift
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n δ : Nat} {f : Nat → Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store

def cap (n δ : Nat) (f : Nat → Nat) := f 0 + limit n δ + δ

namespace Code
variable (c : Code n δ) (b : Bounded n δ f)

theorem within (b : Bounded n δ f) (i : Nat) (h : i ≤ 2*n) :
    f (c.p i) ≤ cap n δ f := by
  have q := c.bound i h
  have := b _ 0 q (Nat.zero_le _)
  unfold cap
  omega

def debit (c : Code n δ) (f : Nat → Nat) := f (c.p 1)

theorem charge (b : Bounded n δ f) (h : 0<n) :
    0<c.debit f ∧ c.debit f≤cap n δ f := by
  have m := (c.moved b 0 (by omega)).1
  simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at m
  exact ⟨by unfold debit;omega,c.within b _ (by omega)⟩

def delta (b : Bounded n δ f) (a : Slot α n) (j : Fin n) : Fin (cap n δ f+1) :=
  ⟨f (c.p (a.after.val+j.val+1)) - f 0,by
    have := a.after.isLt
    have := j.isLt
    have := c.within b (a.after.val+j.val+1) (by omega)
    omega⟩

def branch (b : Bounded n δ f) (a : Slot α n) : Branch α (cap n δ f+1) :=
  ⟨a.key,c.delta b a a.low,c.delta b a a.high⟩

def actions (b : Bounded n δ f) (a : Slot α n) :=
  Trim.code (c.branch b a) (c.debit f)

theorem size (a : Slot α n) : (c.actions b a).length=2*cap n δ f+1 :=
  Trim.total _ _ (c.charge b (by have := a.low.isLt;omega)).2

theorem key (a : Slot α n) :
    ((c.actions b a).map Flow.Inst.key).filterMap id=[a.key] :=
  Trim.key (c.branch b a) _

variable (v : α → Bool)

theorem correct (a : Slot α n) (i : Nat) (hi : i<2*n) :
    Flow.legal (input v) (c.actions b a) ⟨f (c.p i),decide (c.p i=0)⟩ ∧
    Flow.result (input v) (c.actions b a) ⟨f (c.p i),decide (c.p i=0)⟩ =
      ⟨(c.next b).p (count v a i),false⟩ := by
  apply Trim.correct v _ _ _ _ _ (c.charge b (by omega)).1
  simp only [decide_eq_true_eq,c.test i (by omega)]
  cases i with
  | zero =>
    let k := a.after.val + (target v a.toBranch).val
    have e : k < 2*n := by
      have := a.after.isLt
      have := (target v a.toBranch).isLt
      unfold k
      omega
    have r : (target v (c.branch b a)).val=f (c.p (k+1))-f 0 := by
      cases h : v a.key <;> simp [target,k,branch,h,delta]
    have x := c.ordered b (i:=0) (j:=k+1) (by omega) e
    rw [c.zero] at x
    rw [if_pos rfl,r,c.zero,count,if_pos rfl]
    change f 0 + (f (c.p (k+1)) - f 0) = c.shift f k + f (c.p 1)
    rw [c.shift_small b k e]
    omega
  | succ i =>
    rw [if_neg (by omega : i+1≠0),Nat.add_zero,count,if_neg (by omega),Nat.add_sub_cancel]
    exact (c.shift_small b i (by omega)).symm

end Code

end Rule30.Complexity.Sweep.Drift
