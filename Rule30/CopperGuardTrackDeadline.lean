import Rule30.CopperGuardTrackRig

/-!
A single width estimate places the real terminal launch before
the scanner begins. The deadline is a proof of available space
and time. No test at this deadline is performed by the observer.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

open Queue.Binary (age body)

theorem before (b : Board) (x : Word) (i : Nat) (l : live b.program x i)
    (e : age i (b.current x i).tape≤2^(b.index+b.width)) :
    b.commandAt x i<b.opening := by
  have s := (Queue.Binary.reaches (b.initialAge x) l).2.1
  change Board.epoch x+b.stamp x i=age i (b.current x i).tape at s
  have y : b.commandAt x i≤b.unit*b.size := by
    rw [Board.commandAt,s,Board.unit,Board.size,Board.scale,Nat.mul_assoc,←Nat.pow_add]
    exact Nat.mul_le_mul_left _ e
  have t : b.unit*b.size+b.unit≤b.release := by
    rw [Board.release,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have := b.enough
  unfold Board.opening
  omega

theorem after (b : Board) : b.opening<b.due := by
  have := b.opened
  have n : b.trigger≤b.due := Nat.le_add_right _ _
  unfold Board.trigger Board.land at n
  omega

variable (d : Driver) (P w : Word) {h s : Nat} (a : 10≤h)

theorem early (l : w.length=size h) (z : chosen w h=false) :
    date d P w a (finish P w h)<(rig d P w a).opening := by
  obtain ⟨f,g⟩ := forty P w l z
  apply before _ _ _ f
  change age _ (atCommand P w _).tape≤2^(last h+capacity P)
  rw [g,age]
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (small P w l).2)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by decide)

theorem exactStop (A : TrackSignal.Anchor P s) (l : w.length=size h) :
    Halts CTS.next CTS.halted (CTS.initial (source P) (input w)) ↔ chosen w h=false := by
  rw [initial]
  exact TrackSignal.selected A _ _ _ l (get _ l)

theorem witness (A : TrackSignal.Anchor P s) (l : w.length=size h) :
    (rig d P w a).Witness (input w) := by
  refine ⟨matched _ _ _ _ l,?_,?_⟩
  · intro i z
    rw [(answer d P w a).1,(exactStop P w A l).mp ⟨i,z⟩];rfl
  intro z
  rw [(answer d P w a).1,Bool.not_eq_true'] at z
  obtain ⟨f,g⟩ := forty P w l z
  exact ⟨_,f,g,Nat.lt_trans (early _ _ _ _ l z) (after _)⟩

end Rule30.Copper.GuardTrack
