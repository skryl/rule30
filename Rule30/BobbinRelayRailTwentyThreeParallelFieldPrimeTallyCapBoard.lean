import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyCap

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The original five labels execute each weighted formula, re-enter label 2,
and release a count to an unchanged stationary receiver. A later patch will
make the cutoff irreversible.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

namespace Quota
open Rotor
open Rotor.Cap (drive detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

def west (u : Program α) (m : Nat) :=
  tape (Amplifier.chain 0) (Machine.Fixed.preload (pad u m) entrance)
def seed (a : α → Bool) (u : Program α) (m : Nat) :=
  Rec.concat Finger.header 36 (tape (Weight.layout (script a (weight u))) (west u m))
def wall (u : Program α) (m : Nat) := 36+width (weight u)+276+56*pad u m
def core (a : α → Bool) (u : Program α) (m : Nat) :=
  Terminal.board (seed a u m) (wall u m) (cap u m) 2
def clock (a : α → Bool) (u : Program α) (m : Nat) := Terminal.date (index a u m)-2
def anchor (u : Program α) (m : Nat) := Terminal.origin (wall u m) 2

theorem start (a : α → Bool) (u : Program α) (m : Nat) :
    Future (seed a u m) 36 (history.reverse++pattern 2) := by
  refine Race.Guard.agree (by decide) (Finger.start []) ?_
  intro i l
  rw [seed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem source (a : α → Bool) (u : Program α) (m : Nat) :
    Weight.State (seed a u m) 36 1 2 := by
  obtain ⟨p,q⟩ := Live.split (start a u m)
  exact ⟨p,⟨q⟩⟩

theorem counted (a : α → Bool) (u : Program α) (m : Nat) :
    Weight.State (seed a u m) (36+width (weight u))
      (1+(fee (weight u)+5*value a u)) 2 ∧
    drop (seed a u m) (36+width (weight u))=west u m := by
  have v := all a (expand (complement u)) 0
  rw [scales,Nat.zero_add] at v
  change Carries (script a (weight u)) 2 0 2 (5*value a u) at v
  obtain ⟨k,h,g⟩ := Weight.whole _ v.safe
  obtain ⟨w,c⟩ := fixed a (weight u)
  rw [v.count,c,Nat.zero_add] at h
  rw [w,v.next,h] at g
  have d : drop (seed a u m) 36=tape (Weight.layout (script a (weight u))) (west u m) :=
    Rec.tail _ _ _
  obtain ⟨p,q⟩ := Weight.cross g (by decide) (source a u m) d
  exact ⟨⟨p,q⟩,g.after d⟩

theorem ready (a : α → Bool) (u : Program α) (m : Nat) :
    Running (seed a u m) (wall u m) (5*index a u m) false ∧
      drop (seed a u m) (wall u m)=entrance := by
  obtain ⟨f,l⟩ := counted a u m
  obtain ⟨g,r⟩ := Amplifier.release (s:=Machine.Fixed.preload (pad u m) entrance)
    0 (by omega) f l
  have h := Machine.Fixed.add3 (pad u m) (by omega) g r
  have e := (exactIndex a u m).1
  unfold base at e
  rw [show Amplifier.length 0=276 by rfl,
    show 1+(fee (weight u)+5*value a u)+Amplifier.gain 0 2+3*pad u m=5*index a u m by
      unfold Amplifier.gain;omega] at h
  exact h

theorem first (a : α → Bool) (u : Program α) (m t : Nat) :
    Terminal.First (core a u m) t ↔ t=clock a u m := by
  obtain ⟨h,d⟩ := ready a u m
  rw [core,Terminal.first (by unfold wall;omega) h d (included a u m)
    (by unfold Terminal.date;omega)]
  unfold clock Terminal.date
  omega

end Quota

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
