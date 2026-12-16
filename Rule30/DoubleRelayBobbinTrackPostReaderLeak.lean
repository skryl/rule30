import Rule30.DoubleRelayBobbinTrackPostReaderOrder

/-! Auditing appointment disclosure. The two public coordinates, rank and clock scale suffice to recover a live head, with no alphabet hypothesis or tap bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

open TrackChime.Cycle (count pause)
variable (c : Clock) {p : CTS.Program} {w : Word} (h : Live p w)

def ratio (P i T : Nat) := T/(P*2^(3*i+1))
def reduced (P : Nat) (d : Int) (i T : Nat) (A : Int) :=
  ratio P i T - 70*(d+↑T-A).toNat
def reveals (P : Nat) (d : Int) (i T : Nat) (A : Int) :=
  let q := reduced P d i T A
  q%8=6 ∨ q%8=3

include h
theorem factor (i : Nat) :
    tick c p w i=c.P*2^(3*i+1)*(body (Fifo.line p w i)/2+2+TrackChime.Cycle.count c (3*i)+70*c.distance (3*i+1)) := by
  rw [date c h,Resume.wait,←Nat.add_assoc,Resume.extra,Nat.mul_assoc,Nat.mul_add (2^(3*i+1))]
  congr 1
  congr 1
  · rw [formula,skip,if_neg (by decide),pause,Nat.mul_add _ _ (TrackChime.Cycle.count c (3*i))]
    congr 1
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add _ _ 1,Nat.mul_one]
    rw [Nat.mul_add 2,Rotor.Front.Pair.Compass.Queue.twice,Nat.mul_add (2^(3*i))]
    omega
  rw [Nat.pow_succ 2 (3*i+1),Nat.mul_assoc];congr 1;omega

theorem stripped (i : Nat) :
    reduced c.P c.d i (tick c p w i) (pin c p w i) =
    body (Fifo.line p w i)/2+2+TrackChime.Cycle.count c (3*i) := by
  have q : (c.d+↑(tick c p w i)-pin c p w i).toNat=c.distance (3*i+1) := by
    unfold pin Clock.tap;omega
  rw [reduced,q,ratio,factor _ h,Nat.mul_div_cancel_left _ (Nat.mul_pos c.positive (Nat.two_pow_pos _)),
    Nat.add_sub_cancel]

theorem disclosure (i : Nat) :
    reveals c.P c.d i (tick c p w i) (pin c p w i) ↔ bit c p w i=true := by
  simp only [reveals,stripped _ h,read _ h,heads,TrackChime.Cycle.count]
  cases v : Fifo.line p w i with
  | nil => exact False.elim (h i v)
  | cons b u =>
    have z := Rotor.Front.Pair.Compass.Queue.twice u
    cases b <;> cases c.x (c.tap (3*i+1)) <;> simp [body,Bool.toNat] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
