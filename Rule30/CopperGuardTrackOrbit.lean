import Rule30.CopperGuardTrackBoot

/-!
All launches, including the first, are now at their own physical
dates. The ordinary moving parse is unique there. Every generated
second X is read and expanded on that same autonomous trajectory.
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
def liveAt (i : Nat) := live (source P) (input w) i
def window (i : Nat) (x : Row) : Row := fun j =>
  x ((rig d P w a).point (date d P w a i) j)
def parsed (i : Nat) (x : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock d P w a) (Queue.Fast.raw (source P)).length (window d P w a i x) j v=true
def shows (i : Nat) (v : Word) :=
  parsed d P w a i (run (boot d P w a l) (time d P w a i)) i v

theorem moving (a : 10≤h) (l : w.length=size h) (i : Nat) (u : liveAt P w i) :
    window d P w a i (run (boot d P w a l) (time d P w a i))=
      (clock d P w a).row ((rig d P w a).stamp (input w) i) := by
  rw [started _ _ _ _ _ _ u]
  funext j
  exact (rig d P w a).moving _ _ _

theorem unique (a : 10≤h) (l : w.length=size h) (i : Nat) (u : liveAt P w i)
    (j : Nat) (v : Word) :
    parsed d P w a i (run (boot d P w a l) (time d P w a i)) j v ↔
      i=j ∧ v=(atCommand P w i).tape := by
  rw [parsed,moving _ _ _ _ _ _ u]
  obtain ⟨_,f,g⟩ := Queue.Binary.reaches ((rig d P w a).initialAge (input w)) u
  exact Queue.Binary.parsed _ f g _ _

theorem initialTape (a : 10≤h) (l : w.length=size h) (j : Nat) (v : Word) :
    parsed d P w a 0 (boot d P w a l) j v ↔ 0=j ∧ v=input w := by
  have t := unique d P w a l 0 (fun _ e => (Nat.not_lt_zero _ e).elim) j v
  rw [time,Nat.sub_self,run] at t
  exact t

theorem wrote (a : 10≤h) (l : w.length=size h) (u : P≠[]) (i : Nat) (e : i≤h+1) :
    ∃ p b y, shows d P w a l (rank h i) (input (sample w i::y)++packet P p b) ∧
      shows d P w a l (rank h i+8) (input y++packet P p b++packet P p (sample w i)) := by
  have f := reached P w l u
  have q : rank h i≤last h := by
    rcases Nat.eq_or_lt_of_le e with rfl|e
    · exact Nat.le_refl _
    exact Nat.le_of_lt (ordered _ e)
  have z := (small P w l).1
  obtain ⟨p,b,y,m,n⟩ := generated P w l i e
  exact ⟨p,b,y,(unique d P w a l _ (fun j g => f j (by omega)) _ _).mpr ⟨rfl,m.symm⟩,
    (unique d P w a l _ (fun j g => f j (by omega)) _ _).mpr ⟨rfl,n.symm⟩⟩

theorem recovered (a : 10≤h) (l : w.length=size h) (u : P≠[]) :
    shows d P w a l (revival P w h) (input (Track.emit P (chosen w h))) := by
  have q : liveAt P w (revival P w h) := fun j e => reached P w l u j (by omega)
  exact (unique _ _ _ _ _ _ q _ _).mpr ⟨rfl,by rw [returns _ _ l];rfl⟩

end Rule30.Copper.GuardTrack
