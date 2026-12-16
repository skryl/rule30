import Rule30.CopperGuardCompactEncoding

import Rule30.CopperGuardBatchMiss

/-!
The whole Batch family can share a closer detector. The literal
moving clock and the date of the source contact are unchanged.
Every run has the same half-line history through the due tick.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

open Rotor.Front.Pair.Compass
open Pulse (Word)
open Repetition (Failed)

def rig (s n : Nat) : Lodge where
  time := GuardBatch.T s n
  port := (GuardBatch.socket s n).port
  roof := ↑(GuardBatch.socket s n).width
  load v := GuardBatch.seed s n (Siren.encode v)
  panel _ := GuardBatch.fit _ _ _
  clear v i l := by
    rw [GuardBatch.header _ _ _ _ (by omega)]
    exact (GuardBatch.socket s n).north _ l

def row (s n j : Nat) (b : Bool) :=
  (encoding (rig s n)).row (GuardBatch.source s n j b)

variable (s n : Nat)

theorem moved (j : Nat) (b : Bool) (k : Nat) (i : Int) :
    (GuardBatch.board s n j b).row (GuardBatch.stamp s n j b k) i=
      run (row s n j b) (GuardBatch.tick s n j b k)
        (i-station (rig s n)+↑(GuardBatch.tick s n j b k)) :=
  (physical (rig s n) (GuardBatch.source s n j b) (GuardBatch.tick s n j b k) i).symm

theorem slow : 8192≤GuardBatch.T s n := by
  have a := GuardBatch.ageK s n s (Nat.le_refl _)
  have b := GuardBatch.originLt s n s (Nat.le_refl _)
  have g : 2^GuardBatch.rank s n≤GuardBatch.loadAge s n :=
    Nat.le_mul_of_pos_right _ (by omega)
  have u : 0<GuardBatch.target s n := by unfold GuardBatch.target;omega
  have f : 0<(GuardBatch.socket s n).elapsed :=
    Nat.mul_pos (show 0<GuardBatch.mult s n by have := GuardBatch.odd s n;omega) u
  rw [GuardBatch.T,GuardFork.Socket.tick,GuardBatch.fixedPeriod];omega

theorem quicker : due (GuardBatch.T s n)≤32*GuardBatch.T s n ∧
    4*due (GuardBatch.T s n)<(GuardBatch.socket s n).due := by
  have a := slow s n
  have v := (distance (GuardBatch.T s n)).2
  rw [GuardFork.Socket.due,GuardBatch.links]
  unfold GuardBatch.T at *
  omega

theorem equalPrefix (j k : Nat) (b c : Bool) (t : Nat) (l : t≤GuardBatch.T s n)
    (i : Int) (a : i≤31*↑(GuardBatch.T s n)+9*↑t) :
    run (GuardBatch.initialRow s n j b) t i=run (GuardBatch.initialRow s n k c) t i := by
  have f (p : Nat) (u : Bool) :
      Lower (run (GuardBatch.initialRow s n p u) (GuardBatch.T s n)) (GuardBatch.top s n) 4 :=
    (GuardBatch.mounted s n p u).1
  apply agree (f _ _) (f _ _) t l
  have := slow s n
  have := cells (GuardBatch.T s n-t)
  unfold GuardBatch.top;omega

variable (j : Nat) (h : j≤s) (b : Bool)
include h

theorem signal : run ((rig s n).load (GuardBatch.source s n j b))
    (rig s n).time ((rig s n).port+31)=b :=
  GuardBatch.latch _ _ _ h _

theorem halt : Watched.alarm.eventually (row s n j b) ↔
    Halts CTS.next GuardBatch.tag.marked (GuardBatch.start s n j b) := by
  rw [row,exactAlarm,signal _ _ _ h,GuardBatch.marked _ _ _ h]

theorem failed : Failed (run (row s n j b)) 0 ↔
    Halts CTS.next GuardBatch.tag.marked (GuardBatch.start s n j b) := by
  rw [row,broken,signal _ _ _ h,GuardBatch.marked _ _ _ h]

theorem atDate : Watched.Control.First (row s n j false) (due (GuardBatch.T s n)) :=
  report _ _ (signal _ _ _ h false)

theorem dark (t : Nat) : ¬Watched.alarm.fires (run (row s n j true) t) :=
  quiet _ _ (signal _ _ _ h true) _

theorem uniform (t : Nat) (l : t≤due (GuardBatch.T s n)) :
    Lower (run (row s n j b) t) 0 (base (rig s n)+t) := by
  have g : Lower (row s n j b) 0 (base (rig s n)) := by
    rw [row,installed]
    intro i
    rw [start,Copper.place,show station (rig s n)+(0-↑i)=station (rig s n)-↑i by omega,
      lower (rig s n) (GuardBatch.source s n j b)]
  apply Coupler.rhythm g
  intro i k a
  cases b
  · exact (atDate s n j h).2 i (by omega) ((atZero _).mpr a)
  exact dark s n j h i ((atZero _).mpr a)

end Rule30.Copper.GuardCompact
