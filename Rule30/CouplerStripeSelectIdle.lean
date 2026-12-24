import Rule30.CouplerStripeSelectBlock

/-! Idle evolution on a blank eastern side. Every one of
the eight blocks returns after 64 ticks. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right advance start)

def step (z : Nat) := z ^^^ ((z >>> 1) ||| (z >>> 2))

def evolve (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => step (evolve z t)

def Match (x : Row) (i : Int) (v w : Nat) :=
  ∀k : Nat,k<w → x (i+↑k)=v.testBit k

theorem add (z t u : Nat) : evolve z (t+u)=evolve (evolve z t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [←Nat.add_assoc,evolve,ih,evolve]

theorem sound {x : Row} {i : Int} {v w : Nat} (h : Match x i v w)
    (t k : Nat) (u : k+2*t<w) :
    right x t (i+↑k)=(evolve v t).testBit k := by
  induction t generalizing k with
  | zero => rw [start,evolve];exact h _ (by omega)
  | succ t ih =>
    rw [advance,evolve,step,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show i+↑k+1=i+↑(k+1:Nat) by omega,show i+↑k+2=i+↑(k+2:Nat) by omega,
      ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]
    simp [Nat.add_comm]

theorem cycle (r : Record) : evolve (word r) 64=word r := by
  cases r
  decide +revert +kernel

theorem periodic (r : Record) (n : Nat) : evolve (word r) (64*n)=word r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,add,ih,cycle]

theorem bound (x t k : Nat) (l : k≥11) (e : x<2^11) :
    (evolve x t).testBit k=false := by
  induction t generalizing k with
  | zero =>
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [evolve,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

variable {x : Row} {i : Int} {n : Nat} {r : Record}

theorem Loaded.idle (h : Loaded x i n r) (t k : Nat) (u : k+2*t<2*delay n) :
    right x t (i+↑k)=(evolve (word r) t).testBit k :=
  sound (show Match _ _ _ _ from h) t k u

theorem Loaded.approach (h : Loaded x i n r) :
    Match (right x (delay n-6)) i (evolve (word r) 58) 12 := by
  intro k u
  have e := large n
  rw [h.idle _ _ (by omega),show delay n-6=64*n+58 by unfold delay;omega,add,periodic]

theorem Loaded.blank (h : Loaded x i n r) (t : Nat) (j : Int)
    (l : i+11≤j) (u : j+2*↑t<port i n) : right x t j=false := by
  let k := (j-i).toNat
  rw [show j=i+↑k by unfold k;omega,h.idle _ _ (by unfold k;unfold port at u;omega),
    bound _ _ _ (by unfold k;omega) (width r)]

end Rule30.WriteChain.Select
