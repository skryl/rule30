import Rule30.QueueVetoXnorDescend

/-! Both unequal cases reach the same live class. After shortening
to length 19 it enters a fixed 10-cell state. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem core (h : Nat) : Live (layer (length h) 1) := by
  induction h with
  | zero =>
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      match i with
      | 0 => decide +kernel
      | 1 => decide +kernel
      | 2 => decide +kernel
      | i+3 =>
        have z : (Latch.machine P).state (false,layer (length 0) 1) 3=
            (Latch.machine P).state (false,layer (length 0) 1) 2 := by decide +kernel
        rw [Nat.add_comm,Machine.advance,z,←Machine.advance]
        exact ih _ (by omega)
  | succ h ih =>
    exact fourLive (by have := Vane.large h;omega) (by decide) ih

def span (m : Nat) := four (eight (four (four (length (m*3+2)))))
def total (m : Nat) := eight (span m)
def input (m : Nat) (a b : Bool) := pairWord (total m) 972 3300 a b

theorem facts (m : Nat) :
    185≤length (m*3+2) ∧ length (m*3+2)%3=0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show (m+1)*3+2=m*3+2+1+1+1 by omega,length,length,length]
    omega

theorem long (m : Nat) : 90000≤span m ∧ span m%8=1 ∧ span m%3=1 := by
  have g := facts m
  unfold span four eight
  omega

theorem count (m : Nat) : 720000-46≤total m ∧ total m%12=10 := by
  have g := long m
  unfold total eight
  omega

theorem width (m : Nat) (a b : Bool) : (input m a b).length=total m :=
  pair_size (by decide) (by have := count m;omega) _ _

theorem lower (m : Nat) : Live (layer (span m) 121) := by
  have g := facts m
  apply fourLive (j:=31) _ (by decide)
  · apply eightLive (j:=4) _ (by decide)
    · apply fourLive (j:=1) _ (by decide)
      · apply fourLive (j:=1) _ (by decide) (core _)
        omega
      unfold four;omega
    unfold four;omega
  unfold eight four;omega

theorem upper (m : Nat) : Live (layer (span m) 412) := by
  have g := facts m
  apply fourLive (j:=103) _ (by decide)
  · apply eightLive (j:=13) _ (by decide)
    · apply fourLive (j:=4) _ (by decide)
      · apply fourLive (j:=1) _ (by decide) (core _)
        omega
      unfold four;omega
    unfold four;omega
  unfold eight four;omega

end Rule30.QueueVeto.Xnor
