import Rule30.CouplerStripeSelectGatePins

/-! Two bits travel between successive instructions. After a blank run both values can be read directly on fixed offsets of the passing front. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def code (b p z : Bool) :=
  if b then (if p then (if z then 891 else 635) else if z then 787 else 531)
  else if p then (if z then 758 else 246) else if z then 550 else 38

def mark (b p : Bool) (v : Nat) := v=code b p false ∨ v=code b p true

def memory (u : Nat) := (Trail.fly (u%32) 8).testBit 6

def valid (u : Nat) (b p : Bool) :=
  u%4≠0 ∧ u.testBit 0=b ∧ memory u=p

def Carry (x : Row) (j : Int) (b p : Bool) :=
  ∃ u,Match x j u 5 ∧ valid u b p

theorem transfer (v : Nat) (b p : Bool) (h : mark b p v) :
    mark b p (Trail.fly v 4) := by
  rcases h with h|h <;> rw [h] <;> unfold mark <;> cases b <;> cases p <;> decide

theorem visible (b p z : Bool) :
    (code b p z).testBit 0=b ∧ (code b p z).testBit 1=true ∧
    (code b p z).testBit 6=p := by
  decide +revert +kernel

set_option maxHeartbeats 13000000 in
theorem enter (v : Fin 1024) (h : v.val%4≠0) :
    mark (v.val.testBit 0) (memory v.val) (Trail.fly v.val 12) := by
  unfold mark
  decide +revert +kernel

theorem settle (v : Fin 1024) (h : v.val%4≠0) (k : Nat) :
    mark (v.val.testBit 0) (memory v.val) (Trail.fly v.val (12+4*k)) := by
  induction k with
  | zero => exact enter v h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Trail.flyAdd]
    exact transfer _ _ _ ih

end Rule30.WriteChain.Select.Latch
