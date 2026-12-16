import Rule30.TrackLyricWestRapidCM

/-! The only persistent integer can be packed with the two phase
bits. Even on arbitrary raw streams the packed state needs at most
one third of the clock bit length plus a fixed program constant. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open Slots (factor)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

def pack (c : Mark) := 4*c.q+2*c.live.toNat+c.b.toNat
def unpack (n : Nat) : Mark := ⟨n/4,decide (n/2%2=1),decide (n%2=1)⟩

theorem decoded (c : Mark) : unpack (pack c)=c := by
  obtain ⟨q,l,b⟩ := c
  cases l <;> cases b <;> simp [pack,unpack] <;> omega

theorem span (c : Mark) : pack c+1≤4*(c.q+1) := by
  have a : c.live.toNat≤1 := by cases c.live <;> decide
  have b : c.b.toNat≤1 := by cases c.b <;> decide
  unfold pack
  omega

theorem growth (p : CTS.Program) (c : Mark) (a : Bool) :
    (answer p c a).q+1≤factor p*(c.q+1) := by
  have h : c.q+1≤factor p*(c.q+1) := Nat.le_mul_of_pos_left _ (by unfold factor;omega)
  rw [answer]
  split
  · exact Slots.progressBound ..
  split
  · split
    · change 0+1≤_
      omega
    exact Slots.surveyBound ..
  exact h

theorem stored (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    ((register p f t).q+1)^3≤(factor p)^3*(t+1) := by
  induction t with
  | zero =>
    have e : 0<factor p := by unfold factor;omega
    rw [register,Nat.mul_one]
    exact Nat.pow_le_pow_left e _
  | succ t ih =>
    rw [register,update]
    split
    · rename_i b
      have e := small p (register p f t).q (place p t) (shift (register p f t).live+1)
      rw [b.2] at e
      apply Nat.le_trans (Nat.pow_le_pow_left (growth p (register p f t) (f t)) 3)
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (by omega)
    have y := Nat.le_trans ih
      (Nat.mul_le_mul_left _ (show t+1≤t+1+1 by omega))
    split <;> exact y

theorem packed (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    (pack (register p f t)+1)^3≤(4*factor p)^3*(t+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (span (register p f t)) 3)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (stored ..)

theorem capacity (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    (pack (register p f t)+1).log2≤(4*factor p).log2+1+(t+1).log2/3 := by
  let u := pack (register p f t)+1
  let C := 4*factor p
  have a : 2^u.log2≤u := (Nat.le_log2 (by unfold u;omega)).mp (Nat.le_refl _)
  have e : 2^(u.log2*3)<2^((C.log2+1)*3+((t+1).log2+1)) := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left a _) (packed p f t))
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (t+1)
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=C))) 3))
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (Nat.two_pow_pos _))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e
  change u.log2≤C.log2+1+(t+1).log2/3
  omega

end Rule30.TrackLyric.West.Rapid
