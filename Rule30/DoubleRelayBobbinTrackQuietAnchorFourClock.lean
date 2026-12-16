import Rule30.DoubleRelayBobbinTrackQuietAnchorFourSplit
import Rule30.CompassQueueFastBand

/-! One fixed appointment per width. Neither the two data bits nor
their source run enter the search for the exceptional corner. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


def power (n : Nat) := 2^(span n+1)
def base (n : Nat) := 2^(span n+50)
def curve (n i : Nat) := clock.row (base n+510*i) (clock.tap (span n+2))
def offset (n : Nat) := seek gap (power n) (curve n)
def polarity (n : Nat) := curve n (offset n+1)
def input (n : Nat) (a b : Bool) := packet n (polarity n) a b
def contact (n : Nat) := base n+510*offset n-age 0 (input n false false)

variable (n : Nat) (a b : Bool)

theorem anti : Flip (curve n) (power n) := by
  intro i
  rw [curve,curve,Nat.mul_add,←Nat.add_assoc,
    show 510*power n=2^(span n+2)*255 by rw [power,Nat.pow_succ _ (span n+1)];omega,
    clock.stride]
  simp

theorem location : offset n<2*power n ∧ good gap (curve n) (offset n)=true :=
  found (anti n) (show 2^25 ∣ 2^(span n+1) from Nat.pow_dvd_pow _ (by unfold span;omega))

theorem firstAge : age 0 (input n a b)≤base n := by
  have l : (input n a b).length+2≤span n+50 := by
    rw [input,size,span]
    omega
  have t := Nat.pow_le_pow_right (by decide : 0<2) l
  have h := Station.bound (input n a b)
  rw [Nat.pow_add] at t
  rw [age,Nat.pow_zero,Nat.one_mul,base]
  omega

theorem common :
    age 0 (input n a b)+contact n=base n+510*(offset n+a.toNat+gap*b.toNat) := by
  have e := firstAge n false false
  rw [contact,input,ages]
  unfold input at *
  omega

theorem odd : contact n%2=1 := by
  have e := common n false false
  rw [age,Nat.pow_zero,Nat.one_mul,base,Nat.pow_succ'] at e
  omega

theorem capture :
    ray (board (input n a b)) (span n+1) (contact n)=false ↔
      a=true ∧ b=polarity n := by
  have e : ray (board (input n a b)) (span n+1) (contact n)=
      clock.row (age 0 (input n a b)+contact n) (clock.tap (span n+2)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [e,common]
  exact choose (location n).2 a b

def before (n : Nat) (a b : Bool) :=
  date source (input n a b).length (board (input n a b)) 1 1

theorem previous : before n a b<contact n := by
  let w := input n a b
  have k : visit source w.length (board w) 1=span n := rank n _ _ _
  have h : age 0 w+before n a b=
      2^(span n+1)*(shift (span n)+number (line source w (span n))+4*1) := by
    change age 0 w+time (visit source w.length (board w) 1)
      (hands source w.length (board w) (visit source w.length (board w) 1)) 1=_
    rw [k]
    exact address (aligned source w (span n)) 1
  have l : (line source w (span n)).length≤48 := by
    rw [show w=packet n (polarity n) a b from rfl,generated]
    exact small _ _ _
  have g : number (line source w (span n))<2^48 :=
    Nat.lt_of_lt_of_le (Station.bound _) (Nat.pow_le_pow_right (by decide) l)
  have t : shift (span n)≤3 := by unfold shift;split <;> decide
  have z : age 0 w+before n a b<base n := by
    rw [h,base,show span n+50=span n+1+49 by omega,Nat.pow_add 2 (span n+1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have v : age 0 w+contact n≥base n := by rw [show w=input n a b from rfl,common];omega
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
