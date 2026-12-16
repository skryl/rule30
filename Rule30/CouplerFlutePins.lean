import Rule30.CouplerFluteFeedback

/-! A direct installation. Only two cells in the initial row depend on
the two input bits. Any common eastern continuation is permitted. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def install (a : Int) (r s : Bool) (tail : Row) : Row := fun i =>
  if i<a then bit 0 (i-a)
  else if i<a+19 then (key r s).testBit (i-a).toNat
  else tail i

theorem assembled (a : Int) (r s : Bool) (y : Row) :
    Mount (install a r s y) a r s := by
  constructor
  · intro i l
    rw [install]
    split
    · rfl
    rw [show i=a by omega,Int.sub_self,if_pos (by omega)]
    cases r <;> cases s <;> decide +kernel
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<19
  · rw [word_bit _ _ l,install,if_neg (by omega),if_pos (by omega),
      show (a+↑j-a).toNat=j by omega]
  have q : key r s<2^19 := by cases r <;> cases s <;> decide +kernel
  have d := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 19≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q d)]

theorem pins (a : Int) (r s : Bool) (y : Row) :
    install a r s y (a+12)=r ∧ install a r s y (a+9)=(!s) ∧
    ∀u v i,i≠a+12 → i≠a+9 → install a r s y i=install a u v y i := by
  refine ⟨?_,?_,?_⟩
  · rw [install,if_neg (by omega),if_pos (by omega),show (a+12-a).toNat=12 by omega]
    cases r <;> cases s <;> decide +kernel
  · rw [install,if_neg (by omega),if_pos (by omega),show (a+9-a).toNat=9 by omega]
    cases r <;> cases s <;> decide +kernel
  intro u v i l d
  rw [install,install]
  split
  · rfl
  split
  · have q : ∀r s u v : Bool,∀j : Fin 19,j.val≠12 → j.val≠9 →
        (key r s).testBit j.val=(key u v).testBit j.val := by decide +kernel
    exact q r s u v ⟨(i-a).toNat,by omega⟩ (show (i-a).toNat≠12 by omega)
      (show (i-a).toNat≠9 by omega)
  rfl

theorem result (a : Int) (r s : Bool) (y : Row) :
    let z := install a r s y
    source z a 0=4 ∧
    (∀k,source z a (k+1)=code (!(r && s)) k) ∧
    run z 16 (a+1)=(!(r && s)) ∧ run z 32 (a+1)=(r && s) ∧
    (∀t,Report z a t ↔ t=if r && s then 44 else 28) := by
  have e := assembled a r s y
  exact ⟨common e,fun k => (shift _ _ k).trans (compute e k),
    (sensor e).1,(sensor e).2.1,fun _ => report e⟩

theorem intervention (a : Int) (s b : Bool) (y : Row) :
    let x := install a true s y
    let z := change x a 1 b
    z (a+1)=b ∧
    (∀i,i≠a+1 → z i=run x 16 i) ∧
    run z 16 (a+1)=(!b) ∧
    (∀t,Report z a t ↔ t=if b then 12 else 28) := by
  have e := assembled a true s y
  exact ⟨(edited ..).1,(edited ..).2,nextBit e b,fun _ => nextReport e b⟩

end Rule30.Coupler.Flute
