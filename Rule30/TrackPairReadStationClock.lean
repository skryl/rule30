import Rule30.TrackPairReadStation

/-! Non-overlapping comparisons between adjacent columns on the actual
orbit and a time-only reference. Each interval has length 63 times its
starting time. The compared reference is not a supplied answer. -/
namespace Rule30.TrackPairRead.Station
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open Four (stride)
open Serial (mark unpack proposal)
set_option Elab.async false
set_option maxHeartbeats 2100000

def start (p : CTS.Program) (e : Nat) := 2*stride p*2^(6*e)
def epoch (p : CTS.Program) (t : Nat) := (t/(2*stride p)).log2/6
def label (e : Nat) := unpack (e+1).log2 (e+1)
def choice (p : CTS.Program) (e : Nat) :=
  let n := (e+1).log2
  let b := (e+1)%2^n
  let k := Wide.drop (2^n+b)
  Control.key p (n-k) (b/2^k)

theorem openAt (p : CTS.Program) (e : Nat) : e<start p e := by
  have g := Four.enough p
  have a : 6*e<2^(6*e) := Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le (by omega : e<2^(6*e)) (Nat.le_mul_of_pos_left _ (by omega))

theorem next (p : CTS.Program) (e : Nat) : start p (e+1)=64*start p e := by
  rw [start,start,Nat.mul_succ,Nat.pow_add,show 2^6=64 from rfl]
  ac_rfl

theorem within {p : CTS.Program} {t e : Nat} (g : start p e≤t) (h : t<64*start p e) :
    epoch p t=e := by
  have s := Four.enough p
  rw [←next,start,Nat.mul_succ,Nat.mul_comm,←Nat.div_lt_iff_lt_mul (by omega)] at h
  rw [start,Nat.mul_comm,←Nat.le_div_iff_mul_le (by omega)] at g
  have n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g)
  have a := (Nat.le_log2 n).mpr g
  have b := (Nat.log2_lt n).mpr h
  unfold epoch
  omega

theorem allWords (z : Word) : label (mark z-1)=z := by
  obtain ⟨a,b⟩ := Serial.markSize z
  have k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) a
  have d := (Nat.le_log2 (Nat.ne_of_gt k)).mpr a
  have v := (Nat.log2_lt (Nat.ne_of_gt k)).mpr b
  rw [label,Nat.sub_add_cancel (by omega : 1≤mark z),show (mark z).log2=z.length by omega,
    Serial.decode]

theorem named (p : CTS.Program) (e : Nat) :
    choice p e=Control.key p (proposal (label e)).length (Wide.bits (proposal (label e))) := by
  obtain ⟨_,u,v⟩ := Wide.fromLabel (e+1).log2 (e+1)
  simp only [choice,label,u,v]

theorem enough (p : CTS.Program) (e a : Nat) (g : choice p e=some a) :
    age p a≤start p e := by
  rw [named,Control.key] at g
  have b : a<height (proposal (label e)).length := by
    split at g
    · contradiction
    split at g
    · simp only [Option.some.injEq] at g;omega
    contradiction
  have n := Serial.short (label e)
  rw [label,(Wide.unpacked ..).1] at n
  have f : e+1≤2^e := Nat.lt_two_pow_self
  have r := Short.ascending f
  rw [Nat.log2_two_pow] at r
  have d := Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by omega :
    3*(proposal (unpack (e+1).log2 (e+1))).length≤6*e))
  change a+1≤2^(6*e) at d
  have m := Nat.mul_le_mul_left (stride p) d
  have t := Four.enough p
  have z := Nat.mul_pos (by omega : 0<stride p) (Nat.two_pow_pos (6*e))
  unfold age start
  rw [Nat.mul_assoc]
  omega

end Rule30.TrackPairRead.Station
