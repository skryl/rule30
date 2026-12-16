import Rule30.QueueDialCollisionLoss

/-! The later westbound bit crosses the site where the earlier
copy failed. Its flight begins strictly after the earlier collision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
open Copper.Atlas (bank extend)
open Copper.Dart (Ray)
local notation "dep" => Copper.Atlas.depth
local notation "dist" => Copper.Dart.distance
theorem bound (c : Ray) (w : Word) :
    dep c w+4*c.period≤4*(bank c w).period := by
  induction w generalizing c with
  | nil => simp [Copper.Atlas.depth,bank]
  | cons a w ih =>
    have h := ih (Copper.Atlas.extend c a)
    have p := (Copper.Dart.range c a).2
    rw [Copper.Atlas.depth,bank]
    rw [show (Copper.Atlas.extend c a).period=c.period+c.period by rfl] at h
    omega

variable (n : Nat) (b : Bool) (u : Nat)

theorem distant : width n b+2<gap n b := by
  have r : width n b+4*sample.period≤4*(stage n b).period := bound sample (record n b)
  rw [speed,Nat.pow_succ,tickSize] at r
  have a : age 0 (input b)+strobe b 5=price b := ageAt b 5
  have p : price b≤1000 := by cases b <;> decide +kernel
  have g := ageAt b (late n)
  rw [bodyAt] at g
  have l : 9*2^late n≤age (late n) (b::tail n b) := by
    rw [Binary.age,Nat.mul_comm 9]
    exact Nat.mul_le_mul_left _ (by cases b <;> simp [tail,Binary.body,Bool.toNat] <;> omega)
  rw [gap,tickSize]
  have := Nat.pow_le_pow_right (by decide : 0<2) (large n)
  omega

theorem returns :
    let s := wire n b u
    early b+2<s.time ∧
    ∃t, 0<t ∧ t<s.span ∧ s.tip-↑t=spot n b u ∧
      run (seed n b u) (s.time+t) (spot n b u)=b ∧
      run (Copper.flip (run (seed n b u) s.time) s.tip) t (spot n b u)= !b := by
  let s := wire n b u
  let t := gap n b-width n b+2
  have h := distant n b
  have p := (timeOrder n b).1
  have l := lowerBound n b
  have g : s.time=read n b := rfl
  have w : s.span=read n b+1 := rfl
  have k : s.tip-↑t=spot n b u := by
    have e : anchor n b u=s.tip-↑s.time := rfl
    rw [spot,right,e];unfold t;omega
  have z : t<s.span := by unfold t;omega
  refine ⟨by change early b+2<s.time;omega,t,by unfold t;omega,z,k,?_,?_⟩
  · rw [seed,emitted,←k];exact s.path _ _ z
  rw [seed,emitted,←k,s.switch,←s.installed,←run_add]
  exact s.path _ _ z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
