import Rule30.CouplerStripeSelectBankVoteClockResult

/-! At every second controller round the two lower data pins
are p XOR parity and one. Four additional western cells record
the short first returns and permit a uniform gate law. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def base (p : Bool) := seed p true true

def odd (n : Nat) := decide (n%2=1)

def bit (p : Bool) (n : Nat) := p ^^ odd n

def epoch (p : Bool) (n : Nat) := right (base p) (4096*n)

def headWord (p a : Bool) :=
  (word true (p ^^ a) true true <<< 4) + (if a then 2+p.toNat else 0)

def Head (x : Row) (p a : Bool) :=
  ∀i : Nat,x (-4+↑i)=(headWord p a).testBit i

theorem tick (n : Nat) : odd (n+1)=(!odd n) := by
  unfold odd
  by_cases l : n%2=1
  · rw [decide_eq_true l,decide_eq_false (by omega)]
    rfl
  rw [decide_eq_false l,decide_eq_true (by omega)]
  rfl

theorem nextBit (p : Bool) (n : Nat) : bit p (n+1)=(!bit p n) := by
  rw [bit,bit,tick]
  cases p <;> cases odd n <;> rfl

theorem first (p : Bool) : Head (base p) p false := by
  intro i
  rw [base,seed,headWord]
  simp only [Bool.xor_false,Bool.false_eq_true,if_false,Nat.add_zero,Nat.testBit_shiftLeft]
  by_cases l : 4≤i
  · rw [decide_eq_true l,Bool.true_and,if_pos (by omega),show (-4+↑i:Int).toNat=i-4 by omega]
  rw [decide_eq_false l,Bool.false_and,if_neg (by omega)]

theorem transfer (p a : Bool) :
    Select.evolve (headWord p a) 4096=headWord p (!a) := by
  decide +revert +kernel

theorem later {x : Row} {p a : Bool} (h : Head x p a) :
    Head (right x 4096) p (!a) := by
  intro i
  rw [←transfer]
  exact Select.sound (show Select.Match x (-4) (headWord p a) (i+2*4096+1)
    from fun j _ => h j) 4096 i (by omega)

theorem visit (p : Bool) (n : Nat) : Head (epoch p n) p (odd n) := by
  induction n with
  | zero =>
    rw [epoch,Nat.mul_zero,Switch.Register.start]
    exact first p
  | succ n ih =>
    rw [epoch,Nat.mul_succ,Switch.Register.add,tick]
    exact later ih

end Rule30.WriteChain.Select.Bank.Vote.Depth
