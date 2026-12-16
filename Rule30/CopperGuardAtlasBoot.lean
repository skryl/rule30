import Rule30.CopperGuardAtlasRig

/-!
Load the real initial epoch, with the complete moving tape at
tick zero. The stationary alarm neither consults the clock nor
changes its site. Acceptance has a proved first time. Rejection
means permanent silence.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

variable (f : Word → Bool) (x : Word)

def setup : GuardTrack.Origin where
  board := board f x
  tape := bootTape f x
  ready := by
    have g := Nat.lt_trans (first f x) (ahead f x)
    have := (board f x).opened
    change date f x 0≤_
    unfold Board.trigger Board.land
    omega

def encoding := GuardTrack.load (setup f)
def row := (encoding f).row x
def time (i : Nat) := date f x i-date f x 0
def due := (board f x).due-date f x 0
def active (i : Nat) := live (source P) (bootTape f x) i

theorem origin : row f x=run (board f x).row (date f x 0) :=
  GuardTrack.loaded _ _

theorem after (t : Nat) (e : date f x 0≤t) :
    run (row f x) (t-date f x 0)=run (board f x).row t := by
  rw [origin,←run_add,Nat.add_sub_of_le e]

theorem started (i : Nat) (u : active f x i) :
    run (row f x) (time f x i)=run (board f x).row (date f x i) := by
  apply after
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact Nat.le_of_lt ((board f x).orderedAt u (show 0<i+1 by omega))

theorem prior (t : Nat) (l : t<due f x) : ¬Watched.alarm.fires (run (row f x) t) := by
  rw [origin,←run_add]
  exact (board f x).noPremature _ (by unfold due at l;omega)

theorem report (a : f x=true) : Watched.Control.First (row f x) (due f x) := by
  have e := Nat.lt_trans (Nat.lt_trans (first f x) (ahead f x)) (GuardTrack.after _)
  refine ⟨?_,prior f x⟩
  rw [due,after _ _ _ (Nat.le_of_lt e)]
  exact ((board f x).report ((values _ _).1.trans a)).1

theorem quiet (a : f x=false) (t : Nat) : ¬Watched.alarm.fires (run (row f x) t) := by
  rw [origin,←run_add]
  exact (board f x).never ((values _ _).1.trans a) _

theorem detector :
    Watched.alarm.eventually (row f x) ↔ f x=true := by
  cases e : f x
  · exact iff_of_false (fun ⟨t,m⟩ => quiet _ _ e t m) (by decide)
  exact iff_of_true ⟨_,(report _ _ e).1⟩ rfl

theorem sound :
    Watched.alarm.eventually (row f x) ↔
      Halts CTS.next CTS.halted (CTS.initial (source P) (bootTape f x)) :=
  (detector f x).trans (accepts _ _).symm

theorem completion (a : f x=true) :
    time f x (endAt f x)<due f x := by
  have := Nat.lt_trans (first f x) (ahead f x)
  have := early f x a
  have := GuardTrack.after (board f x)
  unfold time due
  omega

end Rule30.Copper.GuardAtlas
