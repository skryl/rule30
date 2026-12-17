import Rule30.TrackPairReadControlDates

/-! Each old appointment is retained. Three spare residue classes
give the three alignments of each label a regular schedule. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Queue (Panel)
open TrackPairRead
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def spare (e : Nat) := 5≤e%16 ∧ e%16≤7
instance (e : Nat) : Decidable (spare e) := by unfold spare;infer_instance

def focus (e j : Nat) := if spare e then e%16-5 else j

def ticket (q : Panel) (e : Nat) : Nat :=
  if spare e then
    let a := e/16
    let n := Control.rank a
    let t := Serial.width q n*(2^n+a/2^(n+1)%2^n)
    if t≤e then t else e
  else e

theorem ticketLe (q : Panel) (e : Nat) : ticket q e≤e := by
  simp only [ticket]
  split
  · split <;> omega
  omega

theorem reserved (q : Panel) (z : Word) : ¬spare (Serial.base q z) := by
  have a : 16 ∣ Serial.base q z := by
    unfold Serial.base Serial.width Serial.scale
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.dvd_mul_right ..
  rw [spare,Nat.mod_eq_zero_of_dvd a];omega

theorem retained (q : Panel) (z : Word) : ticket q (Serial.base q z)=Serial.base q z := by
  rw [ticket,if_neg (reserved q z)]

def payload (z : Word) := Serial.mark z-2^z.length
def revisit (z : Word) (i k : Nat) :=
  let n := z.length
  16*(2^n*(2*(payload z+2^n*k)+1))+(5+i)
def stride (z : Word) := 32*(2^z.length*2^z.length)

variable {z : Word} {i k j : Nat} {q : Panel}

theorem fits (z : Word) : payload z<2^z.length := by
  have g := Serial.markSize z
  rw [Nat.pow_succ] at g
  unfold payload
  omega

theorem aimed (h : i<3) : focus (revisit z i k) j=i := by
  simp only [focus,spare,revisit]
  split <;> omega

theorem returns (h : i<3) (l : Serial.base q z≤revisit z i k) :
    ticket q (revisit z i k)=Serial.base q z := by
  let n := z.length
  let x := payload z+2^n*k
  let a := 2^n*(2*x+1)
  change ticket q (16*a+(5+i))=_
  change Serial.base q z≤16*a+(5+i) at l
  rw [ticket,if_pos (by unfold spare;omega),show (16*a+(5+i))/16=a by omega]
  dsimp only [a]
  rw [Control.value,Nat.pow_succ,←Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), show (2*x+1)/2=x by omega]
  have y := (Nat.add_mul_mod_self_left (payload z) (2^n) k).trans (Nat.mod_eq_of_lt (fits z))
  rw [show x%2^n=payload z from y,show 2^n+payload z=Serial.mark z from
    Nat.add_sub_of_le (Serial.markSize z).1]
  change (if Serial.base q z≤16*a+(5+i) then _ else _)=_
  rw [if_pos l]
  rfl

theorem revisitNext (z : Word) (i k : Nat) :
    revisit z i (k+1)=revisit z i k+stride z := by
  simp only [revisit,stride,Nat.mul_add,Nat.mul_one]
  rw [show 16*(2^z.length*(2*(2^z.length)))=32*(2^z.length*2^z.length) by
    rw [Nat.mul_left_comm (2^z.length) 2,←Nat.mul_assoc]]
  omega

theorem stridePow (z : Word) : stride z=32*2^(2*z.length) := by
  rw [stride,←Nat.pow_add,Nat.two_mul]

theorem economical (q : Panel) (z : Word) : stride z*stride z≤32*Serial.base q z := by
  have x : 32≤Serial.scale q := by
    have p : 0<q.P := q.e.positive q.i
    unfold Serial.scale
    omega
  have u := Nat.mul_le_mul (Nat.mul_le_mul_right (height z.length) x) (Serial.markSize z).1
  change 32*height z.length*2^z.length≤Serial.base q z at u
  rw [Nat.mul_assoc,height,←Nat.pow_add] at u
  rw [stridePow,Nat.mul_assoc,Nat.mul_left_comm (2^(2*z.length)) 32,←Nat.pow_add,
    show 2*z.length+2*z.length=3*z.length+z.length by omega]
  exact Nat.mul_le_mul_left 32 u

theorem affordable (q : Panel) (z : Word) : stride z≤Serial.base q z := by
  have y : 32≤stride z := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have g := Nat.le_trans (Nat.mul_le_mul_right _ y) (economical q z)
  omega

end Rule30.TrackFlag.Walk
