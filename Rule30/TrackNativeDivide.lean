import Rule30.TrackNativeAlarm

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

/-- Count each active channel modulo eight. The arrivals divisible
by eight reach the next cell. Otherwise retain only odd/even. -/
def filter : Nat → Nat → Option Bool
  | 0,_ => none
  | n+1,a => if a%8=0 then filter n (a/8) else some (decide (a%2=1))

variable {u : Word} {a : Nat}

theorem triple (w : 0<a) (g : a%8=0) : level a=level (a/8)+3 := by
  obtain ⟨m,z⟩ := odd (a/8) (by omega)
  apply rank
  have y : a=2^(level (a/8)+3)*(2*m+1) := by
    rw [Nat.pow_add,Nat.mul_comm (2^(level (a/8))),Nat.mul_assoc,
      ←z,show (2:Nat)^3=8 by decide];omega
  exact (congrArg index y).trans (location _ _)

theorem divider (n : Nat) (w : 0<a) :
    filter n a=if 3*n≤level a then none else some (decide (level a%3=0)) := by
  induction n generalizing a with
  | zero => simp [filter]
  | succ n ih =>
    rw [filter]
    by_cases b : a%8=0
    · rw [if_pos b,ih (by omega)]
      have z := triple w b
      rw [z,Nat.mul_succ,show (level (a/8)+3)%3=level (a/8)%3 by omega]
      simp
    have k := (eligible (j:=3) w)
    have e := (eligible (j:=1) w)
    rw [show (2:Nat)^3=8 by decide,Nat.dvd_iff_mod_eq_zero] at k
    rw [Nat.pow_one,Nat.dvd_iff_mod_eq_zero] at e
    rw [if_neg b,if_neg (show ¬3*(n+1)≤level a by omega),
      decide_eq_decide.mpr (show a%2=1 ↔ level a%3=0 by omega)]

theorem cutoffPower (h : u≠[]) (w : epoch u≤a) (r : level a<3*u.length) :
    ¬∃i,a=2^i := by
  rintro ⟨i,rfl⟩
  rw [levelAt] at r
  have v := (origin h).1
  have z := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show i≤TrackNeedle.base u by unfold TrackNeedle.base;omega)
  omega

end Rule30.TrackNative
