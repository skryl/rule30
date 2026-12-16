import Rule30.TrackChimeOctetLink
import Rule30.TrackUniformBeam

/-! At a command, the moving frame agrees with the *same* initial
row everywhere strictly ahead of the physical tap. At the tap itself,
the departure bit equals the command's actual data. -/
namespace Rule30.TrackChime.Pulse
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open Fast (Clock)
open TrackUniform (gate retry)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {P w : Word} {H : Prop} (a : Board P w)

def ray (m i : Nat) := a.device.tap (3*i+1+12*m)
def scale (m : Nat) := 2^(12*m)

theorem aligned (m n : Nat) : n*scale m%35=n%35 := by
  induction m with
  | zero => simp [scale]
  | succ m ih =>
    rw [scale,Nat.mul_succ,Nat.pow_add,←Nat.mul_assoc,Nat.mul_mod,
      show 2^12%35=1 from rfl,Nat.mul_one,Nat.mod_mod]
    exact ih

def due (P w : Word) (i : Nat) (v : Hands) :=
  (gate P w).P * (TrackTriplet.first w + v.elapsed + skip (3*i) false + retry i)

theorem dated (i : Nat) : due P w i (TrackTriplet.arm P w i)=
    (gate P w).P * (TrackTriplet.first w + TrackTriplet.moment P w i + retry i) := by
  rw [due,TrackTriplet.moment,←Nat.add_assoc]

theorem parity (u : Word) :
    decide ((body u/2+72)%2=1)=u.headD false := by
  cases u with
  | nil => decide
  | cons b w =>
    cases b <;> simp [body,Bool.toNat] <;> omega

def Signal (x : Row) (t : Nat) (j : Int) (b : Bool) :=
  Ruler.frame x t j=(x j ^^ b) ∧ ∀k>j,Ruler.frame x t k=x k

theorem capture (h : Latch.Emitter P w H) (m i : Nat) :
    Signal a.x (due P w i (TrackTriplet.arm P w i)*scale m) (ray a m i) (TrackTriplet.samples P w i) := by
  let k := body (TrackTriplet.rest P w i)/2+72
  have z : TrackTriplet.first w+TrackTriplet.moment P w i+retry i=0+2^(3*i+1)*k := by
    rw [TrackUniform.stamp h,Nat.zero_add,Nat.pow_succ,Nat.mul_assoc]
    have := twice (TrackTriplet.rest P w i)
    unfold k
    exact congrArg (Nat.mul (2^(3*i))) (by omega)
  have e : (0+2^(3*i+1)*k)*scale m=0+2^(3*i+1+12*m)*k := by
    rw [Nat.zero_add,Nat.zero_add,scale,Nat.pow_add 2 (3*i+1) (12*m),Nat.mul_right_comm]
  rw [dated,z,Nat.mul_assoc,e,TrackTriplet.valid h]
  change a.device.row _ _=(_ ^^ (TrackTriplet.rest P w i).headD false) ∧ _
  constructor
  · unfold k ray
    rw [Clock.stride,Clock.zero,parity]
    rfl
  intro j l
  have e := a.device.periodic 0 (3*i+1+12*m) k j l
  rw [Clock.zero] at e
  exact e

end Rule30.TrackChime.Pulse
