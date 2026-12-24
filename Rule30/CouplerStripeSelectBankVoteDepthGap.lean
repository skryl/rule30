import Rule30.CouplerStripeSelectBankVoteDepthSource

/-! The first nonzero pair in front of a scan determines its
marker parity and the aligned payload one cell past that pair. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

def spot (k : Nat) (a : Bool) : Int := -2*↑k+↑a.toNat

def slot (k : Nat) : Int := -2*↑k-1

def data (x : Row) (k : Nat) := x (slot k)

def other (x : Row) (k : Nat) := x (-2*↑k)

structure Gap (x : Row) (k : Nat) (a : Bool) : Prop where
  size : 2≤k
  mark : x (spot k a)=true
  clear : ∀i : Int,spot k a<i → i<0 → x i=false
  short : k=2 → a=true ∧ (x 1=true ∨ other x k=true)

theorem nearSpot (k : Nat) (a : Bool) :
    -2*↑k≤spot k a ∧ spot k a≤ -2*↑k+1 := by
  cases a <;> simp [spot] <;> omega

theorem blank (p : Bool) (u : Nat) (i : Int) (l : i<0) : ray (base p) u i=false := by
  induction u generalizing i with
  | zero => simp [ray,base,seed,Rule30.run,show ¬0≤i by omega]
  | succ u ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih i l]
    rfl

theorem leading (p : Bool) (u : Nat) : ray (base p) u 0=true := by
  induction u with
  | zero =>
    rw [ray,Rule30.run]
    change base p 0=true
    cases p <;> decide +kernel
  | succ u ih =>
    rw [Carrier.advance,blank _ _ _ (by omega),blank _ _ _ (by omega),ih]
    rfl

theorem far (p : Bool) (t : Nat) : right (base p) t (-2*↑t)=true := by
  rw [Switch.Register.west,show (-2:Int)*↑t+2*↑t=0 by omega,leading]

theorem least {x : Row} (d : Nat) (l : 0<d) (e : x (-↑d)=true) :
    ∃m : Nat,0<m ∧ m≤d ∧ x (-↑m)=true ∧
      ∀i : Int,-↑m<i → i<0 → x i=false := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases c : ∃m : Nat,0<m ∧ m<d ∧ x (-↑m)=true
    · obtain ⟨m,v,u,w⟩ := c
      obtain ⟨k,b,a,g,h⟩ := ih m u v w
      exact ⟨k,b,by omega,g,h⟩
    refine ⟨d,l,Nat.le_refl _,e,?_⟩
    intro i h y
    cases f : x i with
    | false => rfl
    | true =>
      exfalso
      refine c ⟨(-i).toNat,by omega,by omega,?_⟩
      rw [show -(↑(-i).toNat:Int)=i by omega,f]

end Rule30.WriteChain.Select.Bank.Vote.Depth
