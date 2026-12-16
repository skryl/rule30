import Rule30.CompassQueueFlareResendResult

/-! A qualified low can only miss in the first two rounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
variable {x : Row} {a : Int} {j k n t : Nat}

def catches := zeroes 18 4 &&& zeroes 18 5
def accepts := zeroes 18 4 ||| (full 18 ^^^ zeroes 18 5)
def frameBit (i : Nat) := bit (51+39*↑i)

def admit : Nat → Nat
  | 0 => accepts
  | k+1 =>
      let u := pre 18 (frameBit (30-k)) (admit k)
      if k=10 ∨ k=21 then catches ||| u else u

def allowed := repeatBlock 2048 (Port.hold 0) 7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem certified : (allowed &&& admit 31)=allowed := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
