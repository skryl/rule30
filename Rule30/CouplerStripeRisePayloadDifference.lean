import Rule30.CouplerStripeRiseLimitResult

/-! Finite differences of Boolean time series. At order 2^m the
difference operator compares just the two endpoints. A periodic
column has no nonzero difference of that order or greater. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Column := Nat → Bool

def delta (f : Column) : Nat → Column
  | 0 => f
  | n+1 => fun t => delta f n (t+1) ^^ delta f n t

theorem iterate (f : Column) (m n : Nat) : delta f (m+n)=delta (delta f m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    rw [←Nat.add_assoc,delta,delta,ih]

theorem endpoints (f : Column) (m t : Nat) :
    delta f (2^m) t=(f (2^m+t) ^^ f t) := by
  induction m generalizing f t with
  | zero =>
    rw [Nat.pow_zero,Nat.add_comm 1 t]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two,iterate,ih,ih,ih,Nat.add_assoc]
    exact (show ∀a b c : Bool,((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem full (f : Column) (p : Nat) (e : ∃m : Nat,p=2^m) (t : Nat) :
    delta f p t=(f (p+t) ^^ f t) := by
  obtain ⟨m,rfl⟩ := e
  exact endpoints f m t

theorem zero (f : Column) (p : Nat) (e : ∃m : Nat,p=2^m)
    (h : ∀t,f (p+t)=f t) (k : Nat) (l : p≤k) (t : Nat) : delta f k t=false := by
  induction l generalizing t with
  | refl => rw [full f p e,h,Bool.xor_self]
  | step _ ih => simp [delta,ih]

theorem invert (f : Column) (n : Nat) (l : 0<n) :
    delta (fun t => !f t) n=delta f n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_comm n 1,iterate,iterate f]
    have eq : delta (fun t => !f t) 1=delta f 1 := by
      funext t
      exact (show ∀a b : Bool,((!a) ^^ (!b))=(a ^^ b) by decide) (f (t+1)) (f t)
    rw [eq]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
