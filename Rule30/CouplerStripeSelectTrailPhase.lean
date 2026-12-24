import Rule30.CouplerStripeSelectTrailGate

/-! Two bits travel together. The second bit uses only two equal copies and a following zero. Ten leading cells suffice to propagate the pair. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

def shift (v : Nat) := ((v <<< 2) ^^^ ((v <<< 1) ||| v))%2^10

def fly (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => shift (fly v t)

def phase (b p : Bool) (v : Nat) :=
  if b then (if p then v==891 else v==531)
  else if p then v==246 || v==758 else v==38 || v==550

def inlet (b p : Bool) (v : Nat) :=
  (v.testBit 0 == b) && v.testBit 1 && (v.testBit 2 == p) &&
  (v.testBit 3 == p) && !v.testBit 4

set_option maxHeartbeats 7000000 in
theorem enter (v : Fin 1024) (b p : Bool) (h : inlet b p v.val=true) :
    phase b p (fly v.val 10)=true := by
  decide +revert +kernel

theorem next (v : Nat) (b p : Bool) (h : phase b p v=true) :
    phase b p (fly v 4)=true := by
  cases b <;> cases p <;> simp [phase] at h
  · rcases h with h|h <;> rw [h] <;> decide
  · rcases h with h|h <;> rw [h] <;> decide
  · rw [h];decide
  rw [h];decide

theorem flyAdd (v t u : Nat) : fly v (t+u)=fly (fly v t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [←Nat.add_assoc,fly,ih,fly]

theorem march (v : Fin 1024) (b p : Bool) (h : inlet b p v.val=true)
    (k : Nat) : phase b p (fly v.val (10+4*k))=true := by
  induction k with
  | zero => exact enter v b p h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,flyAdd]
    exact next _ _ _ ih

theorem settled (v : Fin 1024) (b p : Bool) (h : inlet b p v.val=true)
    (n : Nat) : phase b p (fly v.val (delay n-6))=true := by
  rw [show delay n-6=10+4*(12+16*n) by unfold delay;omega]
  exact march _ _ _ h _

end Rule30.WriteChain.Select.Trail
