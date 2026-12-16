import Rule30.DoubleRelayBobbinTrackLatchJitterAdjacentOrigin

/-! A finite-depth reading of the pending tape with a sound end marker.
Once a whole tape is known, a single subsequent interval determines
both the next complete tape and the command spacing immediately. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Interval (oddPart parse)
open Missing (valuation)
set_option Elab.async false

def bias (s : Bool) := if s then 4 else 1
def payment (s : Bool) (d : Nat) :=
  (if s then (if high d then 2 else 8) else 1)*oddPart d+bias s

def Relation (s : Bool) (d z : Nat) (u v : Word) :=
  payment s d+Queue.body u=2^(3*z)*(Queue.body v+bias s)

def sample (s : Bool) (d z : Nat) :=
  let m := 2^(3*z)
  parse z ((m-payment s d%m)%m)

def opening (s : Bool) (d z : Nat) :=
  (sample s d z).bind fun w => if w.length<z then some w else none

def count (s : Bool) (u : Word) (d : Nat) :=
  (valuation (payment s d+Queue.body u)-s.toNat)/3

def advance (s : Bool) (u : Word) (d : Nat) :=
  let z := count s u d
  let x := (payment s d+Queue.body u)/2^(3*z)-bias s
  parse x x

private theorem complement {m x y : Nat} (p : 0<m) (d : (x+y)%m=0) :
    (m-x%m)%m=y%m := by
  have h := Nat.mod_lt x p
  have t := Nat.mod_lt y p
  rw [Nat.add_mod] at d
  by_cases l : x%m+y%m<m
  · rw [Nat.mod_eq_of_lt l] at d
    rw [show x%m=0 by omega,Nat.sub_zero,Nat.mod_self]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at d
  rw [show m-x%m=y%m by omega,Nat.mod_mod]

private theorem size (v : Word) : v.length≤Queue.body v := by
  induction v with
  | nil => exact Nat.zero_le _
  | cons b v ih => rw [List.length_cons,Queue.body];omega

variable {s : Bool} {d z : Nat} {u v : Word}

theorem extract (h : Relation s d z u v) :
    sample s d z=some (u.take z) := by
  have a : (payment s d+Queue.body u)%2^(3*z)=0 :=
    Nat.mod_eq_zero_of_dvd ⟨_,h⟩
  simp only [sample,complement (Nat.two_pow_pos _) a,Interval.body_take]
  exact Interval.parse_body _ _ (by rw [List.length_take];omega)

theorem complete (h : Relation s d z u v) :
    opening s d z=if u.length<z then some u else none := by
  rw [opening,extract h,Option.some_bind]
  split
  · rename_i l
    rw [List.length_take] at l
    rw [if_pos (by omega),List.take_of_length_le (by omega)]
  rename_i l
  rw [List.length_take] at l
  rw [if_neg (by omega)]

private theorem weight (s : Bool) (v : Word) :
    ∃j k,s.toNat≤j ∧ j≤s.toNat+2 ∧ Queue.body v+bias s=2^j*(2*k+1) := by
  cases s
  · have := Queue.twice v
    exact ⟨0,Queue.body v/2,by decide,by decide,by unfold bias;simp;omega⟩
  cases v with
  | nil => exact ⟨2,0,by decide,by decide,rfl⟩
  | cons b v =>
    have := Queue.twice v
    cases b
    · exact ⟨3,Queue.body v/2,by decide,by decide,by simp [Queue.body,bias];omega⟩
    exact ⟨1,2*Queue.body v+2,by decide,by decide,by simp [Queue.body,bias];omega⟩

theorem counted (h : Relation s d z u v) : count s u d=z := by
  obtain ⟨j,k,l,b,y⟩ := weight s v
  rw [count,h,y,←Nat.mul_assoc,←Nat.pow_add,Missing.odd _ _ (by omega)]
  omega

theorem advanced (h : Relation s d z u v) : advance s u d=some v := by
  have f : (payment s d+Queue.body u)/2^(3*count s u d)-bias s=Queue.body v := by
    rw [counted h,h,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.add_sub_cancel]
  simp only [advance,f]
  exact Interval.parse_body _ _ (size _)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape
