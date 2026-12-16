import Rule30.TrackChimePulseRead

/-! All physical crossing times keep the source clock phase. Entire
test strips, including copies, lie in strictly increasing columns. -/
namespace Rule30.TrackChime.Pulse
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate retry stepSize)
open DoubleRelay.Bobbin.Track hiding frame
open Cycle (Board)
open Cycle.Board (base)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {P w : Word} {H : Prop} (a : Board P w) (m : Nat) {i j : Nat}
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m)
include h g l

theorem phase (i : Nat) :
    cross a m i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  have z := TrackUniform.phase h 0 i
  rw [TrackUniform.delivery,TrackUniform.date h] at z
  unfold TrackUniform.turn at z
  rw [cross,date a m h g l,Nat.add_mod,aligned]
  omega

theorem grid (i : Nat) : ∃n,Trio.date 0 (2*n)=cross a m i := by
  have q : 4194304 ∣ (gate P w).P := by
    rw [TrackUniform.period,TrackTriplet.ticks]
    exact Nat.dvd_mul_left_of_dvd (by
      rw [show 192*P.length+284=22+(192*P.length+262) by omega,Nat.pow_add]
      exact Nat.dvd_mul_right (2^22) _) _
  have e : 4194304 ∣ tick a m i := by
    rw [date a m h g l]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd q _) _
  refine ⟨cross a m i/4194304,?_⟩
  unfold Trio.date cross
  omega

theorem interval (i : Nat) :
    tick a m i=base P w i*scale m+140*(stepSize P w i*scale m) := by
  rw [date a m h g l,TrackUniform.delay,Nat.mul_add,Nat.mul_left_comm _ 140,
    Nat.add_mul,Nat.mul_assoc 140]
  rfl

theorem locate (i : Nat) :
    (base P w i*scale m:Int)+137*↑(stepSize P w i*scale m:Nat)≤site a m i := by
  have v : 2*a.R≤stepSize P w i*scale m := Nat.le_trans
    (Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have e := a.lower (3*i+1+12*m)
  rw [Nat.pow_add 2 (3*i+1),Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc,
    show (gate P w).P*2^(3*i)=stepSize P w i from rfl,
    Nat.mul_right_comm (stepSize P w i),←show scale m=2^(12*m) from rfl] at e
  rw [site,column,ray,interval a m h g l]
  omega

theorem positive (i : Nat) : 0<site a m i := by
  have v := locate a m h g l i
  have := Nat.zero_le (base P w i*scale m)
  have z : 0<stepSize P w i*scale m := Nat.mul_pos
    (Nat.mul_pos ((gate P w).e.positive _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  omega

theorem cutoff (p : i<j) : (tick a m i:Int)<site a m j := by
  have b : base P w i*scale m≤base P w j*scale m := Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w p)) _))
  have f : 8*stepSize P w i≤stepSize P w j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z := Nat.mul_le_mul_right (scale m) f
  rw [Nat.mul_assoc] at z
  have v : 0<stepSize P w i*scale m := Nat.mul_pos
    (Nat.mul_pos ((gate P w).e.positive _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have q := locate a m h g l j
  rw [interval a m h g l]
  omega

theorem ordered (p : i<j) (k : Nat) (v : safe a m i k) :
    cross a m i+k<cross a m j ∧ site a m i+↑k<site a m j := by
  have e := cutoff a m h g l p
  have f := openRay a m i k v
  have w := openRay a m j 0 (by unfold safe;unfold wide at l;omega)
  have d := a.device.decreasing (j:=3*i+1+12*m) (k:=3*j+1+12*m) (by omega)
  unfold ray at f w
  unfold site column ray at e ⊢
  unfold cross
  omega

end Rule30.TrackChime.Pulse
