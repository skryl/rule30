import Rule30.TrackPairReadSlots

/-! One clock slot contains a possible reset, then a sample from B,
then a sample from A. The residues modulo three are 0, 1 and 2.
A tie therefore cannot be mistaken for an empty tape. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open Queue (Panel panel body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def ready (p : CTS.Program) (z : Word) : Prop :=
  (written p (proposal z)).length≤(proposal z).length

instance (p : CTS.Program) (z : Word) : Decidable (ready p z) := by
  unfold ready
  infer_instance

def date (p : CTS.Program) (z : Word) (a : Bool) :=
  let h := proposal z
  delay h (written p h)+height h.length*(if a then 3 else 7)

def start (e : Nat) := 4^e*3
def epoch (t : Nat) := (t/3).log2/2
def appointed (e d : Nat) (a : Bool) :=
  d+4^e*((if a then 11 else 7)-d%3)

def day (p : CTS.Program) (z : Word) (i : Nat) (a : Bool) :=
  appointed (slot (panel p) z i) (date p z a) a

def live (p : CTS.Program) (z : Word) (i : Nat) :=
  i<capacity (panel p) z ∧ ready p z

variable {q : Panel} {p : CTS.Program} {z : Word} {i j e t : Nat}

theorem delayLimit {h v : Word} (l : v.length≤h.length) :
    delay h v<2*height h.length := by
  have a := Nat.mul_lt_mul_of_pos_left (Queue.bounded v) (Nat.two_pow_pos (3*(h.length-v.length)))
  rw [←Nat.pow_add,show 3*(h.length-v.length)+3*v.length=3*h.length by omega] at a
  unfold delay height
  omega

theorem early (r : ready p z) (i : Nat) (a : Bool) :
    date p z a<4^(slot (panel p) z i) := by
  let e := slot (panel p) z i
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 3 (short z))
  have d := delayLimit (h:=proposal z) (v:=written p (proposal z)) r
  have g := (room (panel p) z).2.2
  unfold width scale at g
  rw [Nat.mul_assoc 16,Nat.add_mul,Nat.one_mul] at g
  have f : e<4^e := Nat.lt_pow_self (by decide)
  change date p z a<4^e
  unfold date
  change height (proposal z).length≤height z.length at l
  have he : e=base (panel p) z+i := rfl
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem readEpoch (u : start e≤t) (v : t<start (e+1)) : epoch t=e := by
  have m : 4^e=2^(2*e) := by rw [Nat.pow_mul]
  have n : 4^(e+1)=2^(2*e+2) := by rw [←Nat.mul_succ,Nat.pow_mul]
  rw [start,m] at u
  rw [start,n] at v
  have b := (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr u
  have c := (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr v
  have k : t/3≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) b)
  have l := (Nat.le_log2 k).mpr b
  have r := (Nat.log2_lt k).mpr c
  unfold epoch
  omega

theorem increasing {e f : Nat} (l : e<f) : start e<start f := by
  have u := Nat.pow_le_pow_right (by decide : 0<4) (show e+1≤f from l)
  have v : e<4^e := Nat.lt_pow_self (by decide)
  rw [Nat.pow_succ] at u
  unfold start
  omega

theorem ordered {f : Nat} (l : e≤f) : start e≤start f :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)

theorem one (e : Nat) : 4^e%3=1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem signs (e d : Nat) (a : Bool) :
    appointed e d a%3=if a then 2 else 1 := by
  rw [appointed,Nat.add_mod,Nat.mul_mod,one]
  cases a <;> simp <;> omega

theorem times (r : ready p z) (i : Nat) :
    let e := slot (panel p) z i
    start e<day p z i false ∧ day p z i false<day p z i true ∧ day p z i true<start (e+1) := by
  let e := slot (panel p) z i
  have l := early r i false
  have h := early r i true
  have g := Nat.mul_le_mul_left (4^e) (show 5≤7-date p z false%3 by omega)
  have j := Nat.mul_le_mul_left (4^e) (show 7-date p z false%3≤7 by omega)
  have k := Nat.mul_le_mul_left (4^e) (show 9≤11-date p z true%3 by omega)
  have m := Nat.mul_le_mul_left (4^e) (show 11-date p z true%3≤11 by omega)
  simp only [e] at g j k m
  simp only [start,day,appointed,Bool.false_eq_true,if_false,if_true,Nat.pow_succ]
  omega

theorem window (r : ready p z) (i : Nat) (a : Bool) :
    start (slot (panel p) z i)<day p z i a ∧ day p z i a<start (slot (panel p) z i+1) := by
  obtain ⟨u,v,w⟩ := times r i
  cases a <;> omega

theorem dayCode (r : ready p z) (i : Nat) (a : Bool) :
    epoch (day p z i a)=slot (panel p) z i :=
  readEpoch (Nat.le_of_lt (window r i a).1) (window r i a).2

theorem startCode (e : Nat) : epoch (start e)=e :=
  readEpoch (Nat.le_refl _) (increasing (Nat.lt_succ_self _))

end Rule30.TrackPairRead.Serial
