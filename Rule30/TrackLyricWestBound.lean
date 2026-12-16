import Rule30.TrackLyricWestTimer
import Rule30.TrackLyricAge

/-! The slot decoder and its update are small even on arbitrary bit
streams. A single update increases the current slot exponent by at
most a constant factor depending on the fixed eight words. -/
namespace Rule30.TrackLyric.West.Slots
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

def cap (p : CTS.Program) := ((List.ofFn p.rules).map Queue.body).foldr Nat.max 0
def factor (p : CTS.Program) := 25+8*cap p
def gain (p : CTS.Program) := 16*block p*(factor p*factor p)+8

theorem upper (p : CTS.Program) (k : Nat) (a : Bool) :
    Queue.body (Queue.production p (3*k) a)≤cap p := by
  cases a
  · exact Nat.zero_le _
  exact TrackLyric.maxOf
    (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨Queue.phase p (3*k),rfl⟩,rfl⟩)

theorem halfWidth (p : CTS.Program) (n : Nat) :
    (label p n+1)*(label p n+1)≤n+1 := by
  let h := n/block p
  let s := h.log2/2+1
  let m := h/2^s
  have d : m<2^s := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold s;omega))
  have l : m*m≤n := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt d))
    (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.div_le_self ..))
  change (m-1+1)*(m-1+1)≤n+1
  by_cases z : m=0
  · rw [z];omega
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero z : 1≤m)]
  omega

theorem evenDigit (q : Nat) : 8^(Digits.first q)≤8*(q+1) := by
  let x := 7*Digits.packed (Empty.width q) q
  let y := x ^^^ (x+1)
  have l : x≤7*q := Nat.mul_le_mul_left _ Nat.and_le_left
  have g : y<2^((x+1).log2+1) :=
    Nat.xor_lt_two_pow (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_log2_self) Nat.lt_log2_self
  have d : y.log2≤(x+1).log2 := by
    by_cases z : y=0
    · have := Nat.log2_le_self y;omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr g)
  change 8^(y.log2/3)≤_
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(y.log2/3)≤(x+1).log2))
  have := (Nat.le_log2 (by omega : x+1≠0)).mp (Nat.le_refl _)
  omega

theorem magnitude (q : Nat) : 8^(Empty.width q)≤8*(q+1) := by
  rw [Empty.width,Nat.pow_succ']
  apply Nat.mul_le_mul_left
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(q.log2/3)≤q.log2))
  by_cases g : q=0
  · have h := Nat.log2_le_self q
    rw [show q.log2=0 by omega,Nat.pow_zero];omega
  exact Nat.le_succ_of_le ((Nat.le_log2 g).mp (Nat.le_refl _))

theorem skip (q : Nat) (a : Bool) : Queue.skip (3*Digits.first q) a≤24*(q+1) := by
  have u := evenDigit q
  rw [Queue.skip,Nat.pow_succ,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
  split <;> omega

theorem progressBound (p : CTS.Program) (q : Nat) (live a : Bool) :
    increment p q live a+1≤factor p*(q+1) := by
  have h := Nat.mul_le_mul (magnitude q) (upper p (Digits.first q) a)
  rw [Nat.mul_assoc 8,Nat.mul_comm (q+1) (cap p)] at h
  have := skip q a
  rw [factor,Nat.add_mul,Nat.mul_assoc 8]
  unfold increment
  split <;> dsimp only <;> omega

theorem surveyBound (p : CTS.Program) (q : Nat) :
    reopen p q+1≤factor p*(q+1) := by
  have h := Nat.mul_le_mul (evenDigit q) (upper p 0 true)
  rw [Nat.mul_assoc 8,Nat.mul_comm (q+1) (cap p)] at h
  rw [reopen,factor,Nat.add_mul,Nat.mul_assoc 8]
  omega

end Rule30.TrackLyric.West.Slots
