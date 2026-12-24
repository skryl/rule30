import Rule30.CouplerStripeSelectBankVoteDepthAlign

/-! After correction the command always toggles iff the
returned operand is high. The corrected result also returns in a
fixed polarity at the next visit to that slot. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def done (x : Row) (k : Nat) (a : Bool) := right x (finish k a)

structure Repeated (x : Row) (p : Bool) (m k : Nat) (a b : Bool) : Prop where
  scans : Series x p m k a b
  parity : ∀n : Nat,ray (atVisit x m n) (k+3) 7=a
  written : ∀n : Nat,data (done (atVisit x m n) k a) k=(data (atVisit x m n) k ^^ p)
  before : ∀n : Nat,date m n+finish k a<date m (n+1)
  reuse : ∀n : Nat,data (atVisit x m (n+1)) k=(data (done (atVisit x m n) k a) k ^^ (b ^^ a))
  carrier : ∀n : Nat,Carries (done (atVisit x m n) k a) k (4*period m-finish k a) (b ^^ a)

variable {x : Row} {p a b : Bool} {k m : Nat}

theorem retain {u : Nat} (h : data (right x u) k=(data x k ^^ b)) :
    Carries x k u b := by
  intro y e
  have g := Switch.Register.flip e u
  unfold data at h
  rw [h] at g
  exact (show ∀a b c d : Bool,(a ^^ (b ^^ d))=(c ^^ b) → a=(c ^^ d) by decide) _ _ _ _ g

theorem eastAt (g : Gap (field p m) k a)
    (s : Shared (slot k+1) x (base p)) (n : Nat) :
    Shared 0 (atVisit x m n) (base p) := by
  have e : Loaded (field p m) true p true true := by
    have h := ready p (rank m)
    rw [unshifted,←fieldEq] at h
    exact h
  intro i l
  exact (same g s n i (by have := behind k;omega)).trans (eastern e i l)

theorem repeatAt (l : k≤period m) (g : Gap (field p m) k a) (c : Clear p k)
    (s : Shared (slot k+1) x (base p)) : Repeated x p m k a (label p m k) := by
  have h := series l g s
  have f (n : Nat) : data (done (atVisit x m n) k a) k=(data (atVisit x m n) k ^^ p) :=
    corrected (h.scan n) (eastAt g s n) c
  have t (n : Nat) : data (atVisit x m (n+1)) k=
      (data (done (atVisit x m n) k a) k ^^ (label p m k ^^ a)) := by
    rw [progression h,f]
    exact (show ∀x p a b : Bool,(x ^^ p ^^ a ^^ b)=(x ^^ p ^^ (b ^^ a)) by decide) _ _ _ _
  have v : finish k a<4*period m := by
    have e := g.size
    cases a <;> simp [finish] <;> omega
  refine ⟨h,fun n => echo (h.scan n).address (eastAt g s n) c,f,?_,t,?_⟩
  · intro n
    rw [tickDate]
    omega
  intro n
  apply retain
  have u : right (done (atVisit x m n) k a) (4*period m-finish k a)=atVisit x m (n+1) := by
    rw [done,←Switch.Register.add,show finish k a+(4*period m-finish k a)=4*period m by omega,
      atVisit,atVisit,←Switch.Register.add,tickDate]
  rw [u,t]

end Rule30.WriteChain.Select.Bank.Vote.Depth
