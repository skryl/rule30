import Rule30.CopperGuardTrackEdit

/-!
Every prefix of the extra pass is observable on the same
unmodified row as the source, at explicit times and sites.
The four-state scan has its own copy of the power-of-two
letters. It never changes the automaton during an execution.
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

variable (d : Driver) (P w : Word) {h : Nat} (a : 10≤h) (l : w.length=size h)

def instant (i : Nat) := (rig d P w a).instant i-date d P w a 0
def lane (i : Nat) := (rig d P w a).site (h+2-i)-(rig d P w a).shift

theorem withinScan (a : 10≤h) (l : w.length=size h) (i : Nat) (u : i≤h+2) :
    time d P w a (last h)<instant d P w a i ∧
    instant d P w a i<crossing d P w a-date d P w a 0 := by
  obtain ⟨p,q,r⟩ := timing d P w a l
  have m := (rig d P w a).opened
  have n := (rig d P w a).bounds.1
  have v : (rig d P w a).resolve=GuardDuet.span (h+2) := by
    change GuardDuet.span (maps d w h).length=_
    rw [span]
  rw [v,GuardDuet.span,Watched.Control.Motion.Duet.Sync.ticks] at m
  change launch d P w a-date d P w a 0<_ ∧ _
  unfold instant Board.instant Watched.Control.Motion.Duet.Sync.ticks crossing Board.visit
  omega

theorem registers (i : Nat) (u : i≤h+1) :
    let y := run (boot d P w a l) (instant d P w a i)
    let k := lane d P w a i
    y (k+4)=primary (result d w i) ∧ y (k+36)=second (result d w i) := by
  have q : date d P w a 0≤(rig d P w a).instant i :=
    Nat.le_trans (Nat.le_of_lt (ready d P w a l)) (Nat.le_add_right _ _)
  dsimp only
  rw [instant,later _ _ _ _ _ _ q]
  exact read _ _ _ _ _ u

theorem pairResult :
    let y := run (boot d P w a l) (instant d P w a (h+2))
    let k := lane d P w a (h+2)
    y (k+4)=(!chosen w h) ∧ y (k+36)=d.report (chosen w h) (result d w (h+1)) := by
  have q : date d P w a 0≤(rig d P w a).instant (h+2) :=
    Nat.le_trans (Nat.le_of_lt (ready d P w a l)) (Nat.le_add_right _ _)
  dsimp only
  rw [instant,later _ _ _ _ _ _ q,lane,Nat.sub_self]
  exact output _ _ _ _

end Rule30.Copper.GuardTrack
