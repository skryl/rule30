import Rule30.CouplerRankRead

/-! Decode the first three logical digits of a Binary queue from
the next three residue widths above the command address. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)

variable {k : Nat} {a b p q u v : Bool} {x y : Word}

private theorem reduce (w z : Word) (j i : Nat) :
    age j w%2^(j+i)=age j z%2^(j+i) ↔
      (2*body w+5)%2^i=(2*body z+5)%2^i := by
  rw [age,age,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _),congrArg _⟩

private theorem digit (a b : Bool) : (a=b)=(a.toNat=b.toNat) := by
  cases a <;> cases b <;> decide

theorem head :
    age k (a::x)%2^(k+2)=age k (p::y)%2^(k+2) ↔ a=p := by
  have := Bool.toNat_le a
  have := Bool.toNat_le p
  rw [reduce,body,body,digit]
  omega

theorem pair :
    age k (a::b::x)%2^(k+3)=age k (p::q::y)%2^(k+3) ↔ a=p ∧ b=q := by
  have := Bool.toNat_le a
  have := Bool.toNat_le p
  have := Bool.toNat_le b
  have := Bool.toNat_le q
  rw [reduce,body,body,body,body,digit a p,digit b q]
  omega

theorem triple :
    age k (a::b::u::x)%2^(k+4)=age k (p::q::v::y)%2^(k+4) ↔ a=p ∧ b=q ∧ u=v := by
  have := Bool.toNat_le a
  have := Bool.toNat_le p
  have := Bool.toNat_le b
  have := Bool.toNat_le q
  have := Bool.toNat_le u
  have := Bool.toNat_le v
  rw [reduce,body,body,body,body,body,body,digit a p,digit b q,digit u v]
  omega

end Rule30.Coupler.Rank
