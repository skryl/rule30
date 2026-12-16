import Rule30.DoubleRelayBobbinTrackPostRoute

/-! Recovered reads retain an eastward ordering despite the variable
polarity and the extra retry count on nonblank western tapes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackChime.Cycle (pause count)
open TrackTriplet (first moment)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (c : Clock) (P w : Word)
def group (i : Nat) := c.P*2^(3*i)
def gap (i : Nat) := c.distance (3*i+1)
def base (i : Nat) := c.P*(first w+moment P w i)
def increase (i : Nat) := group c i*gap c i

theorem size (i : Nat) : 0<group c i := Nat.mul_pos c.positive (Nat.two_pow_pos _)

theorem gap_le (i : Nat) : gap c i≤increase c i :=
  Nat.le_mul_of_pos_left _ (size _ _)

variable {P w} {i j : Nat} {H : Prop} (h : Latch.Emitter P w H)
include h

theorem interval (i : Nat) :
    base c P w i+140*group c i+140*increase c i≤tick c P w i ∧
    tick c P w i≤base c P w i+210*group c i+140*increase c i := by
  have v : c.P*extra c (3*i)=140*increase c i := by
    rw [extra,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc,show 2^2=4 by rfl,
      increase,group,gap,show 140=4*35 by rfl]
    ac_rfl
  rw [date c h,wait,Nat.mul_add,Nat.mul_add _ (pause c _),v,pause,Nat.pow_succ,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  unfold base group TrackChime.Cycle.count
  split <;> omega

theorem roomy (d : c.d=38) (i : Nat) : 164≤pin c P w i := by
  have l := (interval c h i).1
  have u := size c i
  have f := gap_le c i
  unfold gap at f
  rw [pin,Clock.tap]
  omega

theorem ordered (s : i<j) :
    tick c P w i<tick c P w j ∧ pin c P w i<pin c P w j := by
  have b : base c P w i≤base c P w j := Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w s)) _)
  have d : gap c i<gap c j := by
    have a := c.decreasing (show 3*i+1<3*j+1 by omega)
    unfold Clock.tap at a;unfold gap;omega
  have e : 8*group c i≤group c j := by
    rw [group,group,Nat.mul_left_comm 8,show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have v : increase c i+(gap c j-gap c i)≤increase c j := by
    have p := Nat.mul_le_mul_right (gap c i) (show group c i≤group c j by omega)
    have q := Nat.le_mul_of_pos_left (gap c j-gap c i) (size c j)
    have t := Nat.add_le_add p q
    rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt d)] at t
    exact t
  have u := size c i
  have q := (interval c h j).1
  have r := (interval c h i).2
  unfold gap at d v
  unfold pin Clock.tap
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
