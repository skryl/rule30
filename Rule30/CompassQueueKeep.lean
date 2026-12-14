import Rule30.CompassQueueBody

/-!
Deleting the head and appending independent data does not move or
change the surviving Gray records, even at the boundary with new data.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Tally (point indexed quotient)
open Gray (state)
open Pulse (Word)

theorem sameBit (j : Nat) (u v : Word) (i : Nat) (h : i≤limit j u) :
    (rank j (u++v)).testBit i=(rank j u).testBit i := by
  rw [extend,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (below j u)]
  by_cases z : i<limit j u
  · exact if_pos z
  rw [if_neg z,show i=limit j u by omega,Nat.sub_self,
    Nat.testBit_lt_two_pow (below j u),Nat.testBit_zero]
  have := twice v
  exact decide_eq_false (by omega)

theorem upper (j : Nat) (b : Bool) (w : Word) :
    rank j (b::w)/2^(j+3)=body w := by
  rw [rank,Nat.pow_add,←Nat.div_div_eq_div_mul,quotient,body,show 2^3=8 from rfl]
  cases b <;> simp [Bool.toNat] <;> omega

theorem survives (j : Nat) (b : Bool) (w v : Word)
    (i : Nat) (a : j+3≤i) (h : i<limit j (b::w)) :
    (state (rank (j+3) (w++v))).record i=(state (rank j (b::w))).record i := by
  have e : (state (rank (j+3) (w++v))).record i=(state (rank (j+3) w)).record i := by
    rw [consLimit] at h
    rw [Gray.record,Gray.record,sameBit _ _ _ i (Nat.le_of_lt h),sameBit _ _ _ (i+1) h]
  rw [e,show i=i-(j+3)+(j+3) by omega,Gray.suffix,Gray.suffix,upper,rank,quotient]

theorem high (j : Nat) (u v : Word) (i : Nat) :
    (state (rank j (u++v))).record (i+limit j u)=(state (body v)).record i := by
  rw [Gray.suffix,extend,Nat.add_comm,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (below j u),Nat.add_zero]

end Rule30.Rotor.Front.Pair.Compass.Queue
