import Rule30.CompassSieveProgram

/-!
The two unary fields remain separate. With the second held fixed,
raising the first shifts the panel clock by a positive multiple of
the mask step. The multiplier is bounded before choosing the mask.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word)
open Queue (launch)

def base (n : Nat) := 8^span n
def stride (n : Nat) (u : Word) := Queue.Mask.weight (base n) u
def digit (n c a : Nat) := 2*Queue.Mask.weight 8 (field n c a)
def origin (n : Nat) (u : Word) (a b : Nat) := launch 0 (input n u a b)

theorem highBase (n : Nat) : 2≤base n :=
  Queue.Mask.room _ (Nat.mul_pos (space _) (Abacus.period_pos _))

theorem count (n : Nat) (u : Word) (v : 0<stride n u) : 0<weight u :=
  List.count_pos_iff.mpr ((Queue.Mask.positive (Nat.lt_of_lt_of_le (by decide) (highBase n)) u).mp v)

theorem bound (n c a : Nat) (l : a≤n) : digit n c a<2*base n := by
  have g := Queue.Mask.bound 8 (by decide) (field n c a)
  rw [fieldSize _ _ _ l] at g
  exact Nat.mul_lt_mul_of_pos_left g (by decide)

theorem payload (k z : Nat) :
    Queue.Mask.weight 8 (piece k z)=Queue.Mask.weight 8 (Abacus.copies block z) := by
  rw [piece,Queue.Mask.join,Queue.Mask.blanks,Queue.Mask.zeros,Nat.mul_zero,Nat.add_zero]

theorem increase (n c a b : Nat) (l : b<a) : digit n c b<digit n c a := by
  unfold digit field
  rw [payload,payload]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  have e := grow n c b a l
  obtain ⟨m,g⟩ := Nat.exists_eq_add_of_le (show fill n c b+1≤fill n c a from e)
  rw [g,Nat.add_assoc,Abacus.combine,Queue.Mask.join]
  apply Nat.lt_add_of_pos_right
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  apply (Queue.Mask.positive (Q:=8) (by decide) _).mpr
  rw [Abacus.combine]
  exact List.mem_append.mpr (.inl (by decide))

theorem shift (n a b : Nat) (u : Word) (l : b<a) (h : a≤n) :
    ∃ d, 0<d ∧ d≤2*base n ∧
    origin n u a b=origin n u b b+d*stride n u := by
  let c := weight u
  have y := increase n c a b l
  have z := bound n c a h
  refine ⟨digit n c a-digit n c b,by omega,by omega,?_⟩
  have f : digit n c a=digit n c b+(digit n c a-digit n c b) :=
    (Nat.add_sub_of_le (Nat.le_of_lt y)).symm
  rw [origin,origin,input,input,Queue.added,Queue.added,left,left,Queue.limit,Queue.limit,Queue.Mask.size,
    Queue.Mask.size,Queue.Mask.clocks,Queue.Mask.clocks,fieldSize _ _ _ h,
    fieldSize n _ b (by omega)]
  change _+(_+digit n c a*stride n u)=_+(_+digit n c b*stride n u)+_
  conv => lhs;rw [f,Nat.add_mul]
  omega

theorem past (n a b : Nat) (u : Word) (l : a≤n) :
    origin n u a b≤2^(depth n u.length) := by
  apply Nat.le_trans (Queue.range ..).2
  apply Nat.pow_le_pow_right (by decide)
  rw [Queue.limit,length _ _ _ _ l]
  have := roomAt n u.length
  unfold depth
  omega

theorem available (n h : Nat) : (base n)^h≤2^depth n h := by
  rw [base,show (8:Nat)=2^3 by rfl,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := roomAt n h
  unfold bits at this
  unfold depth
  omega

end Rule30.Rotor.Front.Pair.Compass.Sieve
