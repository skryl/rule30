import Rule30.TrackChimePulse137Support

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! Place the only active contact arbitrarily late along the
array. All westward observations in its past cone are identical to
the all-inactive case, including when both lengths are known. -/

open Steer.Motor.Signal (heard matchAt)
open FanIn (last)

theorem location (n : Nat) : pop (last n)=1 ∧ skips (last n)=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show last (n+1)=false::last n by rw [last,last,Z,Z,List.replicate_succ,List.cons_append],
      pop,skips,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem stand {x : Row} (n : Nat) (j : Int) (h : At x j (Z n)) :
    At x (j+548*↑n) [] := by
  induction n generalizing j with
  | zero => rw [Int.natCast_zero,Int.mul_zero,Int.add_zero];exact h
  | succ n ih =>
    rw [show Z (n+1)=false::Z n by rw [Z,Z,List.replicate_succ]] at h
    rw [show j+548*↑(n+1:Nat)=j+548+548*↑n by omega]
    exact ih _ h.skip

theorem indistinguishable (n r : Nat) (h : fits (n+1) r) :
    heard (install (last n) r) ∧ ¬heard (install (Z (n+1)) r) ∧
      ∀t : Nat,∀i : Int,i+↑t<238+548*↑n →
        run (install (last n) r) t i=run (install (Z (n+1)) r) t i := by
  have f := setup (v:=last n) r (by rw [FanIn.last_length];exact h)
  have g := setup (v:=Z (n+1)) r (by rw [Z_length];exact h)
  have q : 0<pop (last n) := by rw [(location n).1];decide
  have v := f.first q
  rw [(location n).2] at v
  have z := stand _ _ g
  refine ⟨(alarm f).mpr q,?_,?_⟩
  · rw [alarm g,FanIn.none];decide
  intro t i p
  apply light_cone
  intro k _ u
  rw [v.2 _ (by omega),z.below _ (by omega)]

theorem unbounded (n : Nat) : ∃r,fits (n+1) r ∧
    (input (last n) r).length≤43170000*(n+1)+14000000 ∧
    heard (install (last n) r) ∧
    ∀t,matchAt (install (last n) r) t → 238+548*n≤t+11 := by
  obtain ⟨r,g,l⟩ := linear (n+1)
  refine ⟨r,g,l _ (FanIn.last_length n),(indistinguishable _ _ g).1,?_⟩
  intro t e
  have q := setup (v:=last n) r (by rw [FanIn.last_length];exact g)
  have z := earliest q (by rw [(location n).1];decide) t e
  rwa [pin,(location n).2] at z



end Rule30.TrackChime.Pulse137
