import Rule30.CopperAriaLaunch

/-! The first spatial report and both samples of the first temporal report are strictly inside that same high command. The proof uses the actual appendant and clock. -/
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

theorem bill (h : terminal x y r) :
    1058816*2^r≤age (r+1) (iterateSource CTS.next (Scale.initial x y) (r+1)).tape := by
  have p : High (Track.Latch.seed Verse.P) 0 := rfl
  have a := Bellows.highBound Verse.P r 0 (by decide) p
  have b : 2^11*(517*2^r)≤age (r+1) (iterateSource CTS.next (Track.Latch.seed Verse.P) 1).tape :=
    (weight r) ▸ a
  rw [←Nat.mul_assoc] at b
  unfold terminal at h
  rw [Code.plus,h]
  exact b

private theorem timing (q : Socket) (d : Nat) (u : Word) (j : Nat)
    (a : q.elapsed+age 0 u=521*2^j)
    (b : 1058816*2^j≤age (j+1) (state q.prog u (j+1)).tape) :
    Chant.due q+1<launch q d u (j+1) := by
  have l : 259*q.elapsed+332<Queue.Binary.elapsed q.prog u (j+1) := by
    have p := Nat.two_pow_pos j
    rw [Queue.Binary.elapsed]
    omega
  have k := Forte.extra _ _ _ (Unison.bright q) l
  rw [Chant.due,Chant.links,Socket.tick,launch,Refrain.instant,Nat.mul_add q.period]
  omega

theorem beforeNext (h : terminal x y r) :
    Chant.due (rig r x y)+1<date r x y (r+1) :=
  timing _ _ _ _ (appointment h) (bill h)

theorem received (h : terminal x y r) :
    date r x y r<Chant.due (rig r x y)-12 ∧
    Chant.due (rig r x y)+1<date r x y (r+1) ∧
    Watched.Control.First (row r x y) (Chant.due (rig r x y)) ∧
    Bellows.listen (row r x y) (Chant.due (rig r x y)-12) ∧
    ∀t,t<Chant.due (rig r x y)-12 → ¬Bellows.listen (row r x y) t := by
  exact ⟨by rw [authentic h,Chant.due];omega,beforeNext h,ring _ _ _ (Bellows.positive h)⟩

end Rule30.Copper.Aria
