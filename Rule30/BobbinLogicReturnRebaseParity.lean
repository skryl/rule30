import Rule30.BobbinLogicReturnValuationDFA

/-! The two residues 0 and 1 suffice for a valuation-parity problem.
Starting on 5^k with k = 5^t (5z+1), one scaling loop changes this
to 6^k. Stripping the known low one exposes exactly t low zeros and
then another one. Their parity requires two alternating strip states. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
open Calls.Valuation (first)
set_option Elab.async false

inductive Mode where
  | scale
  | strip (even : Bool)
  deriving DecidableEq

def size (t z : Nat) := 5^t*(5*z+1)
def even : Nat → Bool
  | 0 => true
  | t+1 => !even t

def Laws (f : Nat → Mode → Nat → Prop) :=
  ∀d n,
    (f (d+1) .scale (5*n) ↔ f d .scale (6*n)) ∧
    (f (d+1) .scale (5*n+1) ↔ f d (.strip true) n) ∧
    (∀b, f (d+1) (.strip b) (5*n) ↔ f d (.strip (!b)) n) ∧
    (∀b, f (d+1) (.strip b) (5*n+1) ↔ b=true)

variable {f : Nat → Mode → Nat → Prop} (h : Laws f)
include h

theorem strip (d t z : Nat) (b : Bool) :
    f (d+t+1) (.strip b) (size t z) ↔ b=even t := by
  induction t generalizing b with
  | zero =>
    rw [size,Nat.pow_zero,Nat.one_mul]
    exact (h d z).2.2.2 b
  | succ t ih =>
    rw [show size (t+1) z=5*size t z by unfold size;rw [Nat.pow_succ];ac_rfl,
      Nat.add_succ d t,(h _ _).2.2.1,ih,even]
    cases b <;> cases even t <;> decide

theorem inflate (d k n : Nat) :
    f (d+k) .scale (5^k*n) ↔ f d .scale (6^k*n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,show 5^(k+1)*n=5*(5^k*n) by rw [Nat.pow_succ];ac_rfl,
      (h _ _).1,show 6*(5^k*n)=5^k*(6*n) by ac_rfl,
      ih,Nat.pow_succ,Nat.mul_assoc]

theorem executes {d : Nat} (t z : Nat) (g : size t z+t+2≤d) :
    f d .scale (5^(size t z)) ↔ even t=true := by
  let k := size t z
  let e := d-(k+t+2)
  obtain ⟨v,m⟩ := first t (5*z+1)
  have q : 6^k=5*size t (z+v)+1 := by
    rw [show 6^k=_ from m,show 5*z+1+5*v=5*(z+v)+1 by omega,size,Nat.add_comm]
  rw [show d=e+t+1+1+k by unfold e k;omega,
    show 5^(size t z)=5^k*1 by rw [Nat.mul_one],inflate h,
    Nat.mul_one,q,(h _ _).2.1,strip h,eq_comm]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
