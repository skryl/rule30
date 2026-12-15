import Rule30.ForwardLoomRigidityCheck

/-! The time margins are checked for each exclusion. This gives
a finite certificate on an interval of ordinary ticks. -/
namespace Rule30.ForwardLoom.Rigidity
open Ruler (frame)

def Lane.final (r : Lane) (c l u refs : Nat) (stack : Nat) :=
  ∀ p : Fin r.k, covers (ref stack refs p.val) l u p.val 1 (!c.testBit p.val).toNat

instance (r : Lane) (c l u refs : Nat) (stack : Nat) :
    Decidable (r.final c l u refs stack) := by unfold Lane.final;infer_instance

def Lane.verify (r : Lane) (c l u refs : Nat) : Nat → List Nat → Bool
  | stack, [] => decide (r.final c l u refs stack)
  | stack, z::zs => decide (r.check stack (z%2^48) (z/2^48)) &&
      r.verify c l u refs (push stack z) zs

def Forces (r : Lane) (c l u : Nat) :=
  ∀ (x : Row) (j : Int) (d start stop : Nat), Window x j r d start stop →
  ∀t≥start+l,t+u≤stop → frame x t j=c.testBit ((d+t)%r.k)

namespace Trial
variable {a : Trial} {c l u refs stack : Nat}

theorem finish (q : a.Good stack) (z : a.r.final c l u refs stack)
    (t : Nat) (g : a.start+l≤t) (v : t+u≤a.stop) :
    frame a.x t a.j=c.testBit ((a.d+t)%a.r.k) := by
  apply Classical.byContradiction
  intro h
  have p := covered q (z ⟨(a.d+t)%a.r.k,Nat.mod_lt _ a.positive⟩) g v rfl
  have e : read a.x a.j t 1=(frame a.x t a.j).toNat := by simp [read,Center.Reverse.word]
  exact p (e.trans (congrArg Bool.toNat (Bool.eq_not_of_ne h)))

theorem runCheck {zs : List Nat} (q : a.Good stack)
    (z : a.r.verify c l u refs stack zs=true) (t : Nat) (g : a.start+l≤t) (v : t+u≤a.stop) :
    frame a.x t a.j=c.testBit ((a.d+t)%a.r.k) := by
  induction zs generalizing stack with
  | nil =>
    rw [Lane.verify,decide_eq_true_eq] at z
    exact finish q z t g v
  | cons y ys ih =>
    rw [Lane.verify,Bool.and_eq_true,decide_eq_true_eq] at z
    apply ih _ z.2
    intro i e
    cases i with
    | zero => rw [newest];exact sound q z.1
    | succ i =>
      rw [older] at e ⊢
      exact q i e

end Trial

theorem forces (r : Lane) (c l u refs : Nat) (xs : List Nat)
    (k : 0<r.k) (z : r.verify c l u refs 0 xs=true) : Forces r c l u := by
  intro x j d start stop seen t a b
  let trial : Trial := ⟨x,j,r,d,start,stop,k,seen⟩
  have h : trial.Good 0 := by
    intro i g
    simp [get,width,Nat.shiftRight_eq_div_pow] at g
  exact Trial.runCheck h z t a b

end Rule30.ForwardLoom.Rigidity
