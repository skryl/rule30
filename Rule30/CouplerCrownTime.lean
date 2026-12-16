import Rule30.CouplerCrown

/-! A fixed spacer and two independent choices of extra length.
No future tape, launch or truth table is part of the preparation. -/
namespace Rule30.Coupler.Corridor.Crown
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)

def start := 2^187*(2^71+47)-172851263031932406614325
def left := 2^187*33-3670128
def right := 2^187*33-3940769933033472
def units (a b : Bool) := start+left*a.toNat+right*b.toNat
def depth (a b : Bool) (r : Nat) := (2^74*units a b-2)/33+2^262*r
def duration (a b : Bool) (r : Nat) := units a b+2^188*(33*r)
def cycle (a b : Bool) := (units a b-stamp (records a b) 62)/2^188
def copies (a b : Bool) (r : Nat) := cycle a b+33*r

variable (a b : Bool) (r : Nat)

theorem span : 0<depth a b r := by
  have v : 0<(2^74*units a b-2)/33 := by cases a <;> cases b <;> decide +kernel
  exact Nat.add_pos_left v _

theorem additive : depth a b r=depth false false r+
    (2^74*left/33)*a.toNat+(2^74*right/33)*b.toNat := by
  have h : (2^74*units a b-2)/33=(2^74*units false false-2)/33+
      (2^74*left/33)*a.toNat+(2^74*right/33)*b.toNat := by
    cases a <;> cases b <;> decide +kernel
  unfold depth
  rw [h]
  omega

theorem date : length (depth a b r)=q.P*duration a b r := by
  have v : 33*((2^74*units a b-2)/33)+2=2^74*units a b := by
    cases a <;> cases b <;> decide +kernel
  rw [Bobbin.period,length,depth,duration,Nat.mul_add 33,Nat.mul_add (2^74),
    Nat.add_right_comm, v,←Nat.mul_assoc 33,←Nat.mul_assoc (2^188),←Nat.mul_assoc (2^74)]

theorem count : 2^68≤copies a b r := by
  have v : 2^68≤cycle a b := by cases a <;> cases b <;> decide +kernel
  exact Nat.le_trans v (Nat.le_add_right ..)

theorem strobe : duration a b r=stamp (records a b) 62+2^188*copies a b r := by
  have v : units a b=stamp (records a b) 62+2^188*cycle a b := by
    cases a <;> cases b <;> decide +kernel
  rw [duration,v,copies,Nat.mul_add,Nat.add_assoc]

theorem echo : launch 0 (input a b)+duration a b r=
    echoAt 186 (atStep a b 62) (copies a b r) := by
  have h : live source (input a b) 62 := fun _ l => active a b _ (by omega)
  have z := (Focus.Path.reaches h).2
  rw [strobe,Bobbin.stamp,←Nat.add_assoc,←Nat.add_assoc]
  exact congrArg (fun m => m+skip 186 false+2^188*copies a b r) z

end Rule30.Coupler.Corridor.Crown
