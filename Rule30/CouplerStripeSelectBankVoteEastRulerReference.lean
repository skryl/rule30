import Rule30.CouplerStripeSelectBankVoteEastRulerUnique

/-! A single reference for all widths. The first
mismatch in either observed code is exactly the exponent of two
in the next positive round number. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def reference (f : Nat → Nat → Bool) (i : Nat) := !(f (2^i-1) i)

def Disagrees (f : Nat → Nat → Bool) (m k : Nat) :=
  AtWord f m k (reference f) ∧ f m k≠reference f k

variable {f : Nat → Nat → Bool} {m i k u : Nat}

theorem divided (l : i<k) (v : Nat) : ∃d : Nat,2^k*v=2^(i+1)*d := by
  refine ⟨2^(k-(i+1))*v,?_⟩
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le l]

theorem Changes.common (a : Changes f) (e : m+1=2^(i+1)*u) :
    f m i=reference f i := by
  have b : 0<2^i := Nat.pow_pos (by decide)
  have l : 0<u := by
    by_cases z : u=0
    · rw [z,Nat.mul_zero] at e
      omega
    omega
  have r : m=2^i-1+2^i*(2*(u-1)+1) := by
    have y : u=u-1+1 := by omega
    rw [y,Nat.mul_succ,Nat.pow_succ,Nat.mul_two] at e
    rw [Nat.mul_succ,←Nat.mul_assoc,Nat.mul_two]
    omega
  rw [r,a.odd,reference]

theorem Changes.compare (a : Changes f) (e : m+1=2^k*(2*u+1)) :
    Disagrees f m k := by
  constructor
  · intro i l
    obtain ⟨d,g⟩ := divided l (2*u+1)
    exact a.common (e.trans g)
  have b : 0<2^k := Nat.pow_pos (by decide)
  have r : m=2^k-1+2^(k+1)*u := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one] at e
    omega
  rw [r,a.many _ _ (Nat.lt_succ_self k),reference]
  exact (show ∀b : Bool,b≠(!b) by decide) _

theorem Disagrees.priority (a : Disagrees f m k) (n : Nat) :
    Index.priority (f m) (reference f) n=min k n := by
  apply Index.unique (Index.winner ..)
  refine ⟨by omega,fun _ l => a.1 _ (by omega),?_⟩
  intro l
  rw [show min k n=k by omega]
  exact a.2

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
