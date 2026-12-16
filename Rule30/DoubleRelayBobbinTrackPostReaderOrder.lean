import Rule30.DoubleRelayBobbinTrackPostReader
import Rule30.DoubleRelayBobbinTrackPostOrder

/-! Recovered command times and sites increase strictly. A probe can be rediscovered from any row agreeing up to its tap. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

open Resume (group gap increase size gap_le)
variable (c : Clock) {p : CTS.Program} {w : Word} (h : Live p w)

def nominal (c : Clock) (p : CTS.Program) (w : Word) (i : Nat) :=
  c.P*(launch 0 w+(state p w i).elapsed+skip (3*i) false)

theorem rising (p : CTS.Program) (w : Word) {i j : Nat} (l : i<j) :
    nominal c p w i<nominal c p w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := Walker.later p w.length ((code p).row w) j
    unfold Walker.time at a
    have z : nominal c p w j < nominal c p w (j+1) := by
      apply Nat.mul_lt_mul_of_pos_left _ c.positive
      unfold state
      rw [Nat.add_assoc,Nat.add_assoc]
      exact Nat.add_lt_add_left (Nat.lt_of_mul_lt_mul_left a) _
    rcases Nat.lt_or_eq_of_le (by omega : i≤j) with b|rfl
    · exact Nat.lt_trans (ih b) z
    exact z

include h

theorem interval (i : Nat) :
    nominal c p w i+140*group c i+140*increase c i≤tick c p w i ∧
    tick c p w i≤nominal c p w i+210*group c i+140*increase c i := by
  have v : c.P*Resume.extra c (3*i)=140*increase c i := by
    rw [Resume.extra,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc,show 2^2=4 by rfl,
      increase,group,gap,show 140=4*35 by rfl]
    ac_rfl
  rw [tick,follows c h,due,Resume.wait,Nat.mul_add,Nat.mul_add _ (TrackChime.Cycle.pause c _),
    v,TrackChime.Cycle.pause,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
  unfold nominal group TrackChime.Cycle.count
  split <;> omega

theorem ordered {i j : Nat} (s : i<j) :
    tick c p w i<tick c p w j ∧ pin c p w i<pin c p w j := by
  have b := rising c p w s
  have d : gap c i<gap c j := by
    have a := c.decreasing (show 3*i+1<3*j+1 by omega)
    unfold Clock.tap at a;unfold gap;omega
  have e : 8*group c i≤group c j := by
    rw [group,group,Nat.mul_left_comm 8,show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have v : increase c i+(gap c j-gap c i)≤increase c j := by
    have q := Nat.le_mul_of_pos_left (gap c j-gap c i) (size c j)
    have z := Nat.add_le_add (Nat.mul_le_mul_right (gap c i) (show group c i≤group c j by omega)) q
    rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt d)] at z
    exact z
  have u := size c i
  have q := (interval c h j).1
  have r := (interval c h i).2
  unfold gap at d v
  unfold pin Clock.tap
  omega

theorem stable {z : Clock} (a : c.P=z.P) (b : c.d=z.d) (i : Nat)
    (e : ∀j≥c.tap (3*i+1),c.x j=z.x j) :
    tick c p w i=tick z p w i ∧ pin c p w i=pin z p w i := by
  have r := Resume.preserve c a _ e
  have g : c.distance (3*i+1)=z.distance (3*i+1) := by unfold Clock.tap at r;omega
  have f : Resume.wait c (3*i)=Resume.wait z (3*i) := by
    rw [Resume.wait,Resume.wait,TrackChime.Cycle.pause,TrackChime.Cycle.pause,
      Resume.extra,Resume.extra,TrackChime.Cycle.count,TrackChime.Cycle.count,
      g,e _ (Int.le_refl _),r]
  have t : tick c p w i=tick z p w i := by rw [date _ h,date _ h,a,f]
  exact ⟨t,by rw [pin,pin,t,r]⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
