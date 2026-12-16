import Rule30.CopperGuardTrackDriver

/-!
For every exponent h at least ten, the final generated head
has sufficient rank for the entire Duet scanner. All dates,
length bounds and alarm locations depend on P and h alone.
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

theorem affordable (h : Nat) (a : 10≤h) :
    2*GuardDuet.span (h+2)+34≤20*size h := by
  have f (k : Nat) : 6080*(k+10+2)+342≤100*2^(k+10) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k+1+10=k+10+1 by omega,Nat.pow_succ];omega
  have p := f (h-10)
  rw [Nat.sub_add_cancel a] at p
  unfold GuardDuet.span Watched.Control.Motion.Duet.Sync.ticks size
  omega

theorem enough (h : Nat) (a : 10≤h) :
    2*GuardDuet.span (h+2)+34≤last h := by
  have v : rank h 1<last h := ordered h (show 1<h+1 by omega)
  have e : rank h 1=20*size h+8 := by simp [rank,offset]
  have := affordable h a
  omega

variable (d : Driver) (P w : Word) {h : Nat} (a : 10≤h)

def rig (a : 10≤h) : Board where
  program := source P
  fs := maps d w h
  seed := d.seed
  flip := false
  index := last h
  width := capacity P
  k := 0
  room := by rw [span];exact enough h a

def row := (rig d P w a).row
def alarm := (rig d P w a).due
def clock := (rig d P w a).clock (input w)
def date := (rig d P w a).commandAt (input w)

theorem answer :
    (rig d P w a).good=(!chosen w h) ∧
    (rig d P w a).bad=chosen w h ∧
    (rig d P w a).target=(!chosen w h) := by
  have z : (rig d P w a).good=(!chosen w h) := (decisions d w h).1
  rw [Board.bad,Board.target,z,Bool.not_not,show (rig d P w a).flip=false from rfl]
  simp

theorem matched (l : w.length=size h) :
    (rig d P w a).Matches (input w) := by
  obtain ⟨z,u⟩ := command P w l (h+1) (Nat.le_refl _)
  refine ⟨alive P w (i:=last h) (by rw [last,u];simp),⟨z,?_⟩,width P w l⟩
  rw [(answer d P w a).2.2]
  exact u

theorem read (i : Nat) (u : i≤h+1) :
    let b := rig d P w a
    let y := run (row d P w a) (b.instant i)
    let k := b.site (h+2-i)-b.shift
    y (k+4)=primary (result d w i) ∧ y (k+36)=second (result d w i) := by
  obtain ⟨g,e,f⟩ := parts d w u
  have z := (rig d P w a).intermediate _ _ e
  rw [f,count] at z
  exact z

theorem output :
    let b := rig d P w a
    let y := run (row d P w a) (b.instant (h+2))
    let k := b.site 0-b.shift
    y (k+4)=(!chosen w h) ∧ y (k+36)=d.report (chosen w h) (result d w (h+1)) := by
  have z := (rig d P w a).intermediate (maps d w h) [] (List.append_nil _).symm
  change _ ∧ _ at z
  rw [span] at z
  exact ⟨z.1.trans (decisions d w h).1,z.2.trans (decisions d w h).2⟩

end Rule30.Copper.GuardTrack
