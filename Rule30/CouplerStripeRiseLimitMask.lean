import Rule30.CouplerStripeRiseStopResult

/-! A pair of adjacent columns with opposite half-periods forces
a full return on the very next column. The proof works on physical
rays. No temporal parity table is needed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Opp (x : Row) (i : Int) (p : Nat) :=
  ∀t : Nat,right x (p+t) i=(!right x t i)

def diff (x : Row) (i : Int) (p t : Nat) :=
  right x (2*p+t) (i-2) ^^ right x t (i-2)

def mask (x : Row) (i : Int) (p t : Nat) :=
  diff x i p (p+t) ^^ diff x i p t

variable {x : Row} {i : Int} {p : Nat}

theorem twice (h : Opp x i p) (t : Nat) :
    right x (2*p+t) i=right x t i := by
  rw [Nat.two_mul,Nat.add_assoc,h,h,Bool.not_not]

theorem update (h : Opp x i p) (f : Opp x (i-1) (2*p)) (t : Nat) :
    diff x i p (t+1)=(diff x i p t ^^ (!right x t i)) := by
  rw [diff,diff,←Nat.add_assoc,Switch.Register.advance,Switch.Register.advance,
    show i-2+1=i-1 by omega,show i-2+2=i by omega,f,twice h]
  exact (show ∀a b c d : Bool,((a ^^ ((!c) || d)) ^^ (b ^^ (c || d)))=
    ((a ^^ b) ^^ (!d)) by decide) _ _ _ _

theorem odd (h : Opp x i p) (f : Opp x (i-1) (2*p)) (t : Nat) :
    mask x i p (t+1)=(!mask x i p t) := by
  rw [mask,mask,←Nat.add_assoc,update h f,update h f,h,Bool.not_not]
  exact (show ∀a b c : Bool,((a ^^ c) ^^ (b ^^ (!c)))=(!(a ^^ b)) by decide) _ _ _

theorem even (h : Opp x i p) (f : Opp x (i-1) (2*p)) (n : Nat) :
    mask x i p (2*n)=mask x i p 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,odd h f,odd h f,Bool.not_not,ih]

theorem third (h : Opp x i p) (f : Opp x (i-1) (2*p)) (e : ∃n,p=2*n) :
    right x (2*(2*p)) (i-2)=x (i-2) := by
  obtain ⟨n,y⟩ := e
  have a := even h f n
  rw [←y,mask,mask,Nat.add_zero] at a
  have b : diff x i p (2*p)=diff x i p 0 := by
    rw [Nat.two_mul p]
    exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ a
  rw [diff,diff,Nat.add_zero,Switch.Register.start,←Nat.two_mul] at b
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ b

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
