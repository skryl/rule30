import Rule30.TwoQuotientRay

/-!
Two ordinary counters in the exponents of 2 and 3. Only four kinds
of arithmetic order are necessary. Multiplication always succeeds.
An exact division is a nonzero decrement. A failed division is a
zero test and preserves the entire value.
-/
namespace Rule30.Two.Prime
open Quotient (Order Program)
variable {Q : Type}

def pack (x y : Nat) := 2^x*3^y
def encode (c : Config Q) : Quotient.State Q := (c.pc,pack c.x c.y)

def translate : Instr Q → Option (Order Q)
  | .incX q => some ⟨0,1,q,q⟩
  | .incY q => some ⟨0,2,q,q⟩
  | .decX n z => some ⟨1,0,n,z⟩
  | .decY n z => some ⟨2,0,n,z⟩
  | .halt => none

def program (p : Q → Instr Q) : Program Q := fun q => translate (p q)

theorem incX (x y : Nat) : pack (x+1) y=2*pack x y := by
  rw [pack,pack,Nat.pow_succ]
  ac_rfl

theorem incY (x y : Nat) : pack x (y+1)=3*pack x y := by
  rw [pack,pack,Nat.pow_succ]
  ac_rfl

theorem odd (y : Nat) : 3^y%2=1 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem residue (x : Nat) : 2^x%3=1 ∨ 2^x%3=2 := by
  induction x with
  | zero => exact Or.inl rfl
  | succ x ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with a|a <;> rw [a] <;> decide

theorem testX (x y : Nat) : pack x y%2=0 ↔ x≠0 := by
  cases x with
  | zero => simp [pack,odd]
  | succ n => simp [incX]

theorem testY (x y : Nat) : pack x y%3=0 ↔ y≠0 := by
  cases y with
  | zero => simp [pack];have := residue x;omega
  | succ n => simp [incY]

theorem legal (p : Q → Instr Q) (c : Config Q) :
    Quotient.done (program p) (encode c) ↔ stopped p c := by
  simp only [Quotient.done,encode,program,stopped]
  cases p c.pc <;> simp [translate]

theorem action (p : Q → Instr Q) (c : Config Q) :
    Quotient.next (program p) (encode c)=encode (step p c) := by
  obtain ⟨q,x,y⟩ := c
  simp only [Quotient.next,program,encode,step]
  cases h : p q with
  | halt => rfl
  | incX a => simp [translate,Order.eval,Order.accept,incX,Nat.mod_one]
  | incY a => simp [translate,Order.eval,Order.accept,incY,Nat.mod_one]
  | decX a b =>
    cases x with
    | zero => simp [translate,Order.eval,Order.accept,testX]
    | succ i =>
      simp [translate,Order.eval,Order.accept,incX,Nat.mul_div_cancel_left]
  | decY a b =>
    cases y with
    | zero => simp [translate,Order.eval,Order.accept,testY]
    | succ i =>
      simp [translate,Order.eval,Order.accept,incY,Nat.mul_div_cancel_left]

theorem trajectory (p : Q → Instr Q) (c : Config Q) (n : Nat) :
    iterateSource (Quotient.next (program p)) (encode c) n=
      encode (iterateSource (step p) c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iterateSource,action,ih,iterateSource]

theorem equivalent (p : Q → Instr Q) (c : Config Q) :
    Halts (step p) (stopped p) c ↔
      Halts (Quotient.next (program p)) (Quotient.done (program p)) (encode c) := by
  apply exists_congr
  intro n
  rw [trajectory,legal]

end Rule30.Two.Prime
