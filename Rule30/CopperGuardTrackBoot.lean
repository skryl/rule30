import Rule30.CopperGuardTrackOrigin

/-!
A single width-decoding encoder with a total fallback off the
promised language. The first command is at tick zero. Remaining
physical dates use only subtraction of this initial epoch.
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

theorem ready (a : 10≤h) (l : w.length=size h) :
    date d P w a 0<(rig d P w a).opening := by
  have g := matched d P w a l
  have e : 0<last h := by unfold last rank;omega
  exact Nat.lt_trans (g.ordered _ _ e (show last h≤last h+1 by omega))
    (g.launch.symm ▸ g.follow)

def origin (a : 10≤h) (l : w.length=size h) : Origin where
  board := rig d P w a
  tape := input w
  ready := by
    have v := ready d P w a l
    have := (rig d P w a).opened
    change date d P w a 0≤_
    unfold Board.trigger Board.land
    omega

def boot := initialRow (origin d P w a l)
def widthOf (x : Word) := max 10 (x.length/5).log2
def normalized (x : Word) :=
  if x.length=size (widthOf x) then x else List.replicate (size (widthOf x)) false

theorem valid (x : Word) : (normalized x).length=size (widthOf x) := by
  rw [normalized];split
  · assumption
  exact List.length_replicate

def prepare (x : Word) := origin d P (normalized x) (h:=widthOf x)
  (Nat.le_max_left _ _) (valid x)
def encoding := load (prepare d P)

theorem dimensions (a : 10≤h) (l : w.length=size h) :
    widthOf w=h ∧ normalized w=w := by
  have t : widthOf w=h := by
    rw [widthOf,l,size,show 2^h*5/5=2^h by omega,Nat.log2_two_pow,Nat.max_eq_right a]
  exact ⟨t,by rw [normalized,t,if_pos l]⟩

theorem installed (a : 10≤h) (l : w.length=size h) :
    (encoding d P).row w=boot d P w a l := by
  rw [encoding,loaded,boot]
  suffices prepare d P w=origin d P w a l by rw [this]
  have e (x : Word) (n : Nat) (u : 10≤n) (p : x.length=size n) (m : n=h) (s : x=w) :
      origin d P x u p=origin d P w a l := by subst n;subst x;rfl
  exact e _ _ _ _ (dimensions w a l).1 (dimensions w a l).2

def time (i : Nat) := date d P w a i-date d P w a 0
def due := alarm d P w a-date d P w a 0

theorem later (a : 10≤h) (l : w.length=size h) (t : Nat) (u : date d P w a 0≤t) :
    run (boot d P w a l) (t-date d P w a 0)=run (row d P w a) t := by
  change run (run (row d P w a) (date d P w a 0)) _=_
  rw [←run_add,Nat.add_sub_of_le u]

theorem started (a : 10≤h) (l : w.length=size h) (i : Nat)
    (u : live (source P) (input w) i) :
    run (boot d P w a l) (time d P w a i)=run (row d P w a) (date d P w a i) := by
  apply later
  cases i with
  | zero => exact Nat.le_refl _
  | succ k => exact Nat.le_of_lt ((rig d P w a).orderedAt u (show 0<k+1 by omega))

end Rule30.Copper.GuardTrack
