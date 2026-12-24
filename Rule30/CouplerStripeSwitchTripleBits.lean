import Rule30.CouplerStripeSwitchTripleField

/-! Relate the packed field to unrestricted Rule 30 on the entire row. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

theorem given (m : Input) : Agree 139 (field m) background := by
  intro i l
  rw [field,if_pos (by omega)]

theorem ports (m : Input) (t : Nat) :
    ray (field m) t 138=bit 3 t ∧ ray (field m) t 139=false := by
  rw [(given m).after t 138 (by decide),(given m).after t 139 (by decide),
    evolves,evolves,show template 138=3 by decide,show template 139=0 by decide,Switch.zero]
  exact ⟨rfl,rfl⟩

theorem single (q : Bool) (i : Nat) : q.toNat.testBit i=(decide (i=0) && q) := by
  cases q
  · simp
  rw [show true.toNat=2^0 by decide,Nat.testBit_two_pow,Bool.and_true]
  simp [eq_comm]

theorem actual (m : Input) (t i : Nat) :
    ray (field m) t (140+↑i)=(frame m t).testBit i := by
  induction t generalizing i with
  | zero =>
    simp [ray,Rule30.run,field,show ¬140+(↑i:Int)<140 by omega,frame,
      show (140+(↑i:Int)-140).toNat=i by omega]
  | succ t ih =>
    rw [Carrier.advance,localRule,frame,push,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,single,ih i]
    rcases show i=0 ∨ i=1 ∨ 2≤i by omega with rfl|rfl|p
    · rw [show (140:Int)+↑(0:Nat)-2=138 by decide,show (140:Int)+↑(0:Nat)-1=139 by decide,
        (ports m t).1,(ports m t).2]
      simp
    · rw [show (140:Int)+↑(1:Nat)-2=139 by decide,
        show (140:Int)+↑(1:Nat)-1=140+↑(0:Nat) by decide,(ports m t).2,ih]
      simp
    rw [show (140:Int)+↑i-2=140+↑(i-2:Nat) by omega,
      show (140:Int)+↑i-1=140+↑(i-1:Nat) by omega,ih,ih,
      decide_eq_true p,decide_eq_false (show ¬i=0 by omega),decide_eq_true (show 1≤i by omega)]
    simp

theorem pins (m : Input) :
    field m 188=m.u ∧ field m 189=m.v ∧ field m 232=m.a ∧ field m 233=m.b ∧
    field m 279=m.c ∧ field m 280=m.d := by
  cases m
  decide +revert +kernel

theorem east (m : Input) (j : Int) (e : 319≤j) : field m j=false := by
  have v : load m<2^179 := by cases m;decide +revert +kernel
  rw [field,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (by decide) (by omega))

end Rule30.WriteChain.Switch.Triple
