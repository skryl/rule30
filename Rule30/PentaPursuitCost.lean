import Rule30.PentaPursuitBand

/-! The launch date grows like the cube of 2 to the input
length, measured in panel periods. At bounded rank the possible
relative addresses cost only one such bit per input bit. -/
namespace Rule30.Penta.Pursuit
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board age)
open Observer (row)
set_option Elab.async false
variable {N R t r D : Nat} {p : CTS.Program} {w : List Bool}

theorem bodyWidth (w : List Bool) : 2^(3*w.length) ≤ 2*body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 by rfl,body]
    omega

def overhead (r D R : Nat) (p : CTS.Program) :=
  2*r+D+R+width p+7

def room (c : Cursor (row p w) N R) (D : Nat) := (c.ray 0).toNat+D+5

def Small (c : Cursor (row p w) N R) (r D : Nat) :=
  N*room c D*2^overhead r D R p ≤ 2^(2*w.length)

theorem spanBound (c : Cursor (row p w) N R) (r D : Nat) :
    c.span (front p w r D)≤period p w r*room c D := by
  have h : -(2*↑(period p w r)+2) ≤ (board p w).tap r := (Pulse.tap_bounds p w r).1
  have q := positive p w r
  have z := Nat.le_mul_of_pos_left ((c.ray 0).toNat+D) q
  rw [room,Nat.mul_add]
  unfold Cursor.span front
  omega

private theorem rearrange (p : CTS.Program) (w : List Bool) (r D R N K : Nat) :
    2*(period p w (r+D+R+1)*(N*(period p w r*K))) =
      (board p w).P*(2^w.length*(N*K*2^overhead r D R p)) := by
  rw [period,period]
  let P := (board p w).P
  have q : P=2^w.length*2^(width p+5) := by
    unfold P
    rw [power,←Nat.pow_add,Nat.add_assoc]
  have e : 2^overhead r D R p=
      2*2^(r+D+R+1)*2^r*2^(width p+5) := by
    rw [show 2*2^(r+D+R+1)*2^r*2^(width p+5)=
      2^(r+D+R+1)*2^r*2^(width p+5)*2 by ac_rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_succ]
    unfold overhead
    congr 1;omega
  rw [e]
  change 2*(P*_*(N*(P*_*K)))=P*_
  rw [q]
  ac_rfl

theorem budget (c : Cursor (row p w) N R) (h : Small c r D) :
    period p w (r+D+R+1)*(N*c.span (front p w r D))+1≤age p w := by
  have u := Nat.mul_le_mul_left (period p w (r+D+R+1)) (Nat.mul_le_mul_left N
    (spanBound c r D))
  have v := Nat.mul_le_mul_left 2 u
  rw [rearrange] at v
  have e : 2^w.length*(N*room c D*2^overhead r D R p) ≤ 2*(body w+1) := by
    have a := Nat.mul_le_mul_left (2^w.length) h
    rw [←Nat.pow_add,show w.length+2*w.length=3*w.length by omega] at a
    have b := bodyWidth w
    omega
  have q := Nat.le_trans v (Nat.mul_le_mul_left _ e)
  rw [age,formula,Nat.pow_zero,Nat.one_mul]
  rw [Nat.mul_left_comm _ 2] at q
  omega

theorem byLaunch (c : Cursor (row p w) N R) (h : Small c r D)
    (a : age p w≤t) (g : front p w r D≤c.ray t) : c.Locked t :=
  lock c g (Nat.le_trans (budget c h) a)

end Rule30.Penta.Pursuit
