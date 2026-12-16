import Rule30.TrackPairReadShortSlots

/-! Each date lies in the decoded clock slot and has the required
residue modulo three. All shifts preserve the winning prefix. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open Serial (scale slot capacity base date proposal ready live)
set_option Elab.async false
set_option maxHeartbeats 2000000

def beginAt (p : CTS.Program) (z : Word) := start (panel p) (base (panel p) z)
def appointed (n e d : Nat) (a : Bool) :=
  9*e*pad n+pad n*((if a then 8 else 4)-d%3)+d
def day (p : CTS.Program) (z : Word) (i : Nat) (a : Bool) :=
  appointed z.length (slot (panel p) z i) (date p z a) a

variable {q : Panel} {p : CTS.Program} {z : Word} {i j n t : Nat}

theorem shift (p : CTS.Program) (z : Word) : legal p z (day p z) := by
  have l : later z ∣ pad z.length := by
    have h := Serial.short z
    rw [later,level,pad,show 16=2^4 from rfl,←Nat.pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  intro i a
  obtain ⟨k,b⟩ := l
  unfold day appointed
  rw [b,Nat.mul_comm (9*_),Nat.mul_assoc (later z),Nat.mul_assoc (later z),←Nat.mul_add,
    Nat.add_comm]
  exact ⟨_,rfl⟩

theorem zero (p : CTS.Program) (z : Word) : beginAt p z%3=0 := by
  unfold beginAt start
  rw [Nat.mul_assoc,Nat.mul_mod];simp

theorem one (n : Nat) : pad n%3=1 := by
  rw [pad,Nat.pow_mul,show 2^4=16 from rfl,show 16=4^2 from rfl,←Nat.pow_mul,←Nat.pow_add]
  exact Serial.one _

theorem signs (n e d : Nat) (a : Bool) : appointed n e d a%3=if a then 2 else 1 := by
  rw [appointed,Nat.add_mod,Nat.add_mod (9*e*pad n),Nat.mul_mod (9*e),Nat.mul_mod 9,Nat.mul_mod (pad n),one]
  cases a <;> simp <;> omega

theorem early (r : ready p z) (a : Bool) : date p z a<pad z.length := by
  have u := Serial.delayLimit (h:=proposal z) (v:=written p (proposal z)) r
  have m : height (proposal z).length≤2^(4*z.length) :=
    Nat.pow_le_pow_right (by decide) (by have := Serial.short z;omega)
  unfold date pad
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem boundsAt (r : live p z i) :
    start (panel p) (slot (panel p) z i)<day p z i false ∧
    day p z i false<day p z i true ∧ day p z i true<limit (panel p) (slot (panel p) z i) := by
  have a := early r.2 false
  have b := early r.2 true
  have g := Nat.mul_le_mul_left (pad z.length) (show 2≤4-date p z false%3 by omega)
  have h := Nat.mul_le_mul_left (pad z.length) (show 4-date p z false%3≤4 by omega)
  have k := Nat.mul_le_mul_left (pad z.length) (show 6≤8-date p z true%3 by omega)
  have m := Nat.mul_le_mul_left (pad z.length) (show 8-date p z true%3≤8 by omega)
  simp only [start,limit,day,appointed,Bool.false_eq_true,if_false,if_true,span,sizeAt r.1]
  rw [Nat.mul_succ,Nat.add_mul]
  omega

theorem window (r : live p z i) (a : Bool) :
    start (panel p) (slot (panel p) z i)<day p z i a ∧
    day p z i a<limit (panel p) (slot (panel p) z i) := by
  obtain ⟨u,v,w⟩ := boundsAt r
  cases a <;> omega

theorem dayCode (r : live p z i) (a : Bool) :
    epoch (panel p) (day p z i a)=slot (panel p) z i :=
  inverse r.1 (Nat.le_of_lt (window r a).1) (window r a).2

theorem afterStart (r : live p z i) (a : Bool) : beginAt p z<day p z i a :=
  Nat.lt_of_le_of_lt (ordered (Nat.le_add_right ..)) (window r a).1

theorem old (r : live p z i) (a : Bool) (u : j<i) :
    day p z j a<day p z i true := by
  have l := separated (q:=panel p) (show slot (panel p) z j<slot (panel p) z i by unfold slot;omega)
  exact Nat.lt_trans (window (show live p z j from ⟨Nat.lt_trans u r.1,r.2⟩) a).2
    (Nat.lt_of_le_of_lt l (window r true).1)

theorem startCode (p : CTS.Program) (z : Word) :
    epoch (panel p) (beginAt p z)=base (panel p) z :=
  origin (Serial.room (panel p) z).1

end Rule30.TrackPairRead.Short
