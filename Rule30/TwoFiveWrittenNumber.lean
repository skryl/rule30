import Rule30.TwoFiveWrittenPacket

/-! A base-four operand with one zero spacer immediately below its
leading digit. Decrementing it changes the leading digit and the
wrap flag exactly as in ordinary base four. -/
namespace Rule30.Two.Feedback.Five.Written
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (Digit digits value mirrored minus borrow)

structure Operand where
  count : Nat
  k : Nat
  lo : Nat
  hi : Digit
  small : lo<4^(k+1)
  deriving DecidableEq, Repr

namespace Operand

def span (u : Operand) := 4^(u.k+1)
def ordinary (u : Operand) := u.lo+u.span*u.hi.val
def packed (u : Operand) := u.lo+4^(u.k+2)*u.hi.val

theorem bound (u : Operand) : u.packed<4^(u.k+2+1) := by
  have a := Nat.mul_le_mul_left (4^(u.k+2)) (show u.hi.val≤3 by omega)
  have b : u.lo<4^(u.k+2) := Nat.lt_of_lt_of_le u.small
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [packed,Nat.pow_succ _ (u.k+2)]
  omega

def debit (u : Operand) : Rearm.Command := ⟨u.count,u.k+2,u.packed,u.bound⟩

def ofNat (count n : Nat) : Operand :=
  let k := Joint.width n - 1
  let b := 4^(k+1)
  have l : 0<b := Nat.pow_pos (by decide)
  have e : n<b*4 := by
    unfold b
    rw [←Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (Joint.width_ok _) (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  ⟨count,k,n%b,⟨n/b,(Nat.div_lt_iff_lt_mul l).mpr
    (by rw [Nat.mul_comm];exact e)⟩,Nat.mod_lt _ l⟩

theorem ordinary_ofNat (count n : Nat) : (ofNat count n).ordinary=n :=
  Nat.mod_add_div _ _

def carry (u : Operand) (b : Bool) := !b && decide (u.lo=0)
def state (u : Operand) (b : Bool) := Packet.result u.hi (u.carry b)
def rest (u : Operand) := digits (u.lo/4) u.k

theorem span_pos (u : Operand) : 0<u.span := Nat.pow_pos (by decide)
theorem rest_length (u : Operand) : u.rest.length=u.k := digits.length ..

theorem rest_value (u : Operand) : value u.rest=u.lo/4 := by
  apply digits.valueOf
  rw [Nat.div_lt_iff_lt_mul (by decide : 0<4),← Nat.pow_succ]
  exact u.small

private theorem split (m k : Nat) :
    digits m (k+2)=digits m k ++ digits (m/4^k) 2 := by
  induction k generalizing m with
  | zero => simp [digits]
  | succ k ih =>
    conv => rhs; rw [digits]
    rw [show k.succ+2=(k+2)+1 by omega,digits,ih,Nat.div_div_eq_div_mul,
      ← Nat.pow_succ',List.cons_append]

theorem shape (u : Operand) :
    Joint.digits u.debit.k u.debit.a=u.rest ++ [0,u.hi] := by
  have eq : mirrored (mirrored u.packed (u.k+2+1)/4) (u.k+2)=u.packed/4 := by
    have h := u.bound
    rw [Nat.pow_succ] at h
    unfold mirrored
    rw [Nat.pow_succ _ (u.k+2)]
    omega
  have arithmetic : u.packed/4=u.lo/4+4^u.k*(4*u.hi.val) := by
    rw [packed,Nat.pow_succ' (n:=u.k+1),Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide),
      Nat.pow_succ,Nat.mul_assoc]
  change digits (mirrored (mirrored u.packed (u.k+2+1)/4) (u.k+2)) (u.k+2)=_
  have lt : u.lo/4<4^u.k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<4),← Nat.pow_succ]
    exact u.small
  rw [eq,arithmetic,split,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt lt,Nat.zero_add]
  have high (d : Digit) : digits (4*d.val) 2=[0,d] := by decide +revert +kernel
  rw [high]
  suffices ext : ∀ a r k, digits (a+4^k*r) k=digits a k by rw [ext];rfl
  intro a r k
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have p : (a+4^(k+1)*r)%4=a%4 := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    conv => rhs; rw [digits]
    rw [digits,Fin.ext (show
      (⟨(a+4^(k+1)*r)%4,Nat.mod_lt _ (by decide)⟩ : Digit).val=
        (⟨a%4,Nat.mod_lt _ (by decide)⟩ : Digit).val from p),
      Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide),ih]

theorem low (u : Operand) : (Joint.low u.debit.k u.debit.a).val=3 ↔ u.lo%4=0 := by
  change (4^(u.k+2+1)-1-u.packed)%4=3 ↔ _
  have h := u.bound
  rw [Nat.pow_succ] at h ⊢
  have e : u.packed%4=u.lo%4 := by
    rw [packed,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
  omega

theorem flag (u : Operand) (b : Bool) : Packet.wrap (u.state b)=u.debit.apply b := by
  have e : u.debit.a=0 ↔ u.lo=0 ∧ u.hi.val=0 := by
    change u.lo+4^(u.k+2)*u.hi.val=0 ↔ _
    simp [Nat.mul_eq_zero,Nat.ne_of_gt (Nat.pow_pos (by decide) : 0<4^(u.k+2))]
  rw [state,(Packet.decode _ _).2,borrow,carry,Rearm.Command.apply]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,e,and_assoc]

theorem balance (u : Operand) (b : Bool) :
    (Packet.top (u.state b)).val+(u.carry b).toNat=
      u.hi.val+4*(Packet.wrap (u.state b)).toNat := by
  rw [state,(Packet.decode _ _).1,(Packet.decode _ _).2]
  exact (show ∀ (d : Digit) (q : Bool),
    minus d q+q.toNat=d.val+4*(borrow d q).toNat by decide) _ _

theorem divide (u : Operand) (b : Bool) (v r : Nat) (h : u.lo<r)
    (eq : v+(!b).toNat=u.lo+r*u.hi.val+r*4*(Packet.wrap (u.state b)).toNat) :
    v/r=(Packet.top (u.state b)).val := by
  have a := congrArg (fun z => r*z) (u.balance b)
  simp only [Nat.mul_add,←Nat.mul_assoc] at a
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    by_cases e : u.lo=0 <;> cases b <;> simp [carry,e] at a eq <;> omega
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
  by_cases e : u.lo=0 <;> cases b <;> simp [carry,e] at a eq <;> omega

theorem quotient (u : Operand) (b : Bool) :
    (u.ordinary+u.span*4*(Packet.wrap (u.state b)).toNat-(!b).toNat)/u.span=
      (Packet.top (u.state b)).val := by
  apply u.divide b _ u.span u.small
  by_cases e : u.lo=0 ∧ u.hi.val=0
  · have h : u.hi=0 := Fin.ext e.2
    cases b <;> simp [ordinary,e.1,h,state,carry,Packet.wrap,Packet.result] <;>
      have := u.span_pos <;> omega
  have z : 0<u.ordinary := by
    unfold ordinary
    have := u.span_pos
    have nz : u.hi.val≠0 → 0<u.span*u.hi.val :=
      fun p => Nat.mul_pos (by omega) (by omega)
    by_cases l : u.hi.val=0 <;> omega
  change _=u.ordinary+_
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;> omega

end Operand
end Rule30.Two.Feedback.Five.Written
