import Rule30.CompassDuetRace

/-!
Two actual low Gray records A and B, plus the high count X.
At comparison the low records are both one. Three commands clear
them and increment X. Three more commands restore both records
and increment X again.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Gray (gray)

structure Triple where
  x : Nat
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def read (n : Nat) : Triple := ⟨high n,bit n,(gray n).testBit 1⟩

theorem field (p : Program) (x : Nat) {d : Nat} (v : d<8) :
    read (baseAt p x+d)=⟨x,(gray d).testBit 0,(gray d).testBit 1⟩ := by
  have u : (baseAt p x+d) >>> 3=upper p x := by
    rw [Nat.shiftRight_eq_div_pow,baseAt,show 2^3=8 by decide,Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt v,Nat.add_zero]
  have g (i : Nat) (h : i<3) : (baseAt p x+d).testBit i=d.testBit i := by
    have e : (baseAt p x+d)%2^3=d := by
      rw [baseAt,show 2^3=8 by decide,Nat.mul_add_mod,Nat.mod_eq_of_lt v]
    conv => rhs;rw [←e]
    rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
  rw [read,high,u,upper,Radix.recover (by decide),bit,Gray.bit,Gray.bit,Gray.bit,Gray.bit,
    g 0 (by decide),g 1 (by decide),g 2 (by decide)]

theorem slotAt (b : Bool) (p : Program) (x r : Nat) {i : Nat} (u : i<6) :
    track b p x (6*r+i)=order b p (x+2*r) i := by
  rw [track,Nat.mul_add_div (by decide),Nat.div_eq_of_lt u,Nat.add_zero r,
    Nat.mul_add_mod,Nat.mod_eq_of_lt u]

theorem table (b : Bool) (p : Program) (x r : Nat) :
    let y := x+2*r
    let s := fun i => read (track b p x (6*r+i))
    s 0=⟨y,true,true⟩ ∧
      s 1=(if b then ⟨y+1,true,true⟩ else ⟨y,false,true⟩) ∧
      s 2=(if b then ⟨y+1,true,false⟩ else ⟨y+1,false,true⟩) ∧
      s 3=⟨y+1,false,false⟩ ∧ s 4=⟨y+2,false,false⟩ ∧
      s 5=⟨y+2,true,false⟩ ∧ s 6=⟨y+2,true,true⟩ := by
  dsimp only
  have e : track b p x (6*r+6)=baseAt p (x+2*r+2)+2 := by
    rw [show 6*r+6=6*(r+1)+0 by omega,slotAt _ _ _ _ (by decide),
      show x+2*(r+1)=x+2*r+2 by omega];rfl
  rw [e]
  cases b <;> simp only [slotAt _ _ _ _ (by decide : 0<6),slotAt _ _ _ _ (by decide : 1<6),
    slotAt _ _ _ _ (by decide : 2<6),slotAt _ _ _ _ (by decide : 3<6),
    slotAt _ _ _ _ (by decide : 4<6),slotAt _ _ _ _ (by decide : 5<6),
    order,if_true,Bool.false_eq_true,if_false]
  all_goals
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      first | rw [field _ _ (by decide)];rfl
            | exact field _ _ (d:=0) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Duet
