import Rule30.CouplerStripeSelectRearmLoop

/-! After entry, the raw word occurs exactly at multiples
of six. This bound concerns one moving station examined each tick. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right west)
open Carrier (ray Agree)

def address (f b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => address f b k ^^ f

theorem unchanged (b : Bool) (k : Nat) : address false b k=b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [address,ih,Bool.xor_false]

theorem alternating (b : Bool) (k : Nat) :
    address true b (2*k)=b ∧ address true b (2*k+1)=(!b) := by
  induction k with
  | zero => cases b <;> decide
  | succ k ih =>
    have a : address true b (2*(k+1))=b := by
      rw [show 2*(k+1)=2*k+1+1 by omega,address,ih.2]
      cases b <;> rfl
    exact ⟨a,by rw [address,a,Bool.xor_true]⟩

variable {x : Row} {f b : Bool}

theorem zero (x : Row) : ray x 0=x := by
  funext j
  simp [ray,Rule30.run]

theorem Armed.every (h : Armed x f b) (k : Nat) :
    Armed (ray x (6*k)) f (address f b k) := by
  induction k with
  | zero => rw [Nat.mul_zero,zero,address];exact h
  | succ k ih => rw [Nat.mul_succ,Carrier.add,address];exact ih.again

theorem transfer (x : Row) (t : Nat) (i : Int) :
    ray x t i=right x t (i-2*↑t) := by
  rw [west,Int.sub_add_cancel]

theorem relocate (x : Row) (t : Nat) (i : Int) (f : Bool) :
    mark (ray x t) i f ↔ mark (right x t) (i-2*↑t) f := by
  constructor
  · intro h k u
    rw [show i-2*↑t-20+↑k=i-20+↑k-2*↑t by omega,←transfer,h k u]
  intro h k u
  rw [transfer,show i-20+↑k-2*↑t=i-2*↑t-20+↑k by omega,h k u]

theorem Armed.exact (h : Armed x f b) (t : Nat) :
    mark (ray x t) 0 f ↔ t%6=0 := by
  let k := t/6
  let r := t%6
  have a := h.every k
  rw [show t=6*k+r by unfold k r;omega,Carrier.add,
    show (6*k+r)%6=r by unfold r;omega]
  constructor
  · intro e
    rw [relocate] at e
    have g := a.pattern.next r (by unfold r;omega)
    rw [e.current] at g
    have z := (shades f ⟨r,by unfold r;omega⟩).2.mp g.symm
    change r=0 ∨ r=6 at z
    unfold r at *
    omega
  intro e
  rw [e,zero]
  exact a.pattern

end Rule30.WriteChain.Select.Rearm
