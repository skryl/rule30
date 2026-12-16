import Rule30.QueueDialChorusResult

/-! Even the entire 72-tick local transmitter window after the blocker test precedes the successful regenerated launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

private theorem elapsedBound (k x y z m u : Nat) (e : x<y) (odd : m%2=1)
    (f : y+2^(k+192)*m=z) (g : u≤2*(512*2^(k+1))+5) :
    512*x+u+72<512*z := by
  have b := Nat.le_mul_of_pos_right (2^(k+192)) (show 0<m by omega)
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show k+3≤k+192 by omega)
  rw [show k+3=k+1+1+1 from rfl,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at a
  rw [Nat.pow_succ] at g
  have := Nat.two_pow_pos k
  omega

theorem earlierGate (w : Word) (d : Nat) (p : w≠[]) :
    moment w d+(prior w d).stage.endAt+72<launch w d := by
  have e := Binary.earlier (loaded w d) rfl (infinite p (early w d+192))
    (show early w d<early w d+192 by omega)
  obtain ⟨m,o,f⟩ := Unison.difference (loaded w d) rfl (infinite p (late w d))
    (show early w d+192<late w d by have := indices w d;omega)
  have u := (prior w d).stage.distances.2.2.2
  change _≤2*(q.period*2^(early w d+1))+5 at u
  change q.period*stamp w (early w d)+_+72<q.period*stamp w (late w d)
  have h : q.period=512 := Collision.tickSize
  rw [h] at u ⊢
  exact elapsedBound _ _ _ _ _ _ e o f u

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
