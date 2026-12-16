import Rule30.CopperAriaPath

/-! If the requested index is a real return, the launch is exactly at the plate tick and the moving head site is the literal sender pin. No intervening translation in time is needed. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Bellows (terminal)

variable {r x y : Nat}

theorem command (h : terminal x y r) : (rig r x y).command=r := by
  have l := Bellows.later h
  rw [Forte.setup] at l
  change Verse.chosen (min x y) (max x y)+7<r at l
  exact Nat.max_eq_right (by omega)

theorem reserve (h : terminal x y r) : age 0 (tape x y)≤2^r := by
  have l := Bellows.later h
  exact Nat.le_trans (Refrain.startAge x y) (Nat.pow_le_pow_right (by decide) (by omega))

theorem appointment (h : terminal x y r) :
    (rig r x y).elapsed+age 0 (tape x y)=521*2^r := by
  have g := Bellows.positive h
  have a := command h
  change target r (min x y) (max x y)=r at a
  have z := reserve h
  change 521*2^target r (min x y) (max x y)-Verse.number (min x y) (max x y) true+_=_
  rw [a,Nat.min_eq_left g,Nat.max_eq_right g]
  change 521*2^r-age 0 (tape x y)+age 0 (tape x y)=_
  omega

theorem authentic (h : terminal x y r) :
    date r x y r=(rig r x y).tick := by
  have g := command h
  have z := (supplies r x y).trans (decide_eq_true (Bellows.positive h))
  rw [installed] at z
  have d := returnTime (rig r x y) (delta r x y) (tape x y)
    (by have := large r x y;omega) (adjusted r x y) z
    (by rw [g];exact appointment h) (by rw [g];exact reserve h)
    (by
      rw [g]
      change (iterateSource CTS.next (Scale.initial x y) r).tape=singleton
      rw [show iterateSource CTS.next (Scale.initial x y) r=Track.Latch.seed Verse.P from h]
      rfl)
  rw [g] at d
  exact d

def headSite (r x y j : Nat) := site (rig r x y) (delta r x y) (tape x y) j

theorem coincident (h : terminal x y r) :
    headSite r x y r=Chant.port (rig r x y) := by
  have g := command h
  have d := direct (rig r x y) (delta r x y) (tape x y)
    (by rw [g];exact authentic h)
  rw [g] at d
  exact d

theorem contact (h : terminal x y r) :
    run (row r x y) (date r x y r) (headSite r x y r)=true := by
  rw [authentic h,coincident h,supplies]
  exact decide_eq_true (Bellows.positive h)

theorem high (h : terminal x y r) : value r x y r=true := by
  have z := contact h
  rw [installed] at z
  exact z

end Rule30.Copper.Aria
