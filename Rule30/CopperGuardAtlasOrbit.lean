import Rule30.CopperGuardAtlasBoot

/-!
A unique full parse at every launch. In particular the
expanded address calculation, the selected raw tag head,
and the later recurrent or depleted tape all occur on this
same trajectory.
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
def clock := (board f x).clock (bootTape f x)
def window (i : Nat) (z : Row) : Row := fun j =>
  z ((board f x).point (date f x i) j)
def parsed (i : Nat) (z : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock f x) (Queue.Fast.raw (source P)).length (window f x i z) j v=true
def seen (i : Nat) (v : Word) := parsed f x i (run (row f x) (time f x i)) i v

theorem moving (i : Nat) (u : active f x i) :
    window f x i (run (row f x) (time f x i))=
      (clock f x).row ((board f x).stamp (bootTape f x) i) := by
  rw [started _ _ _ u]
  funext j
  exact (board f x).moving _ _ _

theorem unique (i : Nat) (u : active f x i) (j : Nat) (v : Word) :
    parsed f x i (run (row f x) (time f x i)) j v ↔
      i=j ∧ v=(actual f x i).tape := by
  rw [parsed,moving _ _ _ u]
  obtain ⟨_,m,n⟩ := Queue.Binary.reaches ((board f x).initialAge (bootTape f x)) u
  exact Queue.Binary.parsed _ m n _ _

theorem initial (j : Nat) (v : Word) :
    parsed f x 0 (row f x) j v ↔ 0=j ∧ v=bootTape f x := by
  have t := unique f x 0 (fun _ e => (Nat.not_lt_zero _ e).elim) j v
  rw [time,Nat.sub_self,run] at t
  exact t

theorem reached (i : Nat) (l : i≤revival f x) : active f x i :=
  fun j e => ongoing f x j (by omega)

theorem loaded : seen f x (shift x) (input (expanded f x)) := by
  have g : shift x≤revival f x := Nat.le_add_right _ _
  refine (unique _ _ _ (reached f x _ g) _ _).mpr ⟨rfl,?_⟩
  have t := shifted f x 0
  rw [Nat.add_zero] at t
  rw [actual,t]
  rfl

theorem tested : ∃ z,seen f x (index x) (f x::z) := by
  have g : index x≤revival f x := by have := limits f x;omega
  obtain ⟨z,q⟩ := head f x
  exact ⟨z,(unique _ _ _ (reached f x _ g) _ _).mpr ⟨rfl,q.symm⟩⟩

theorem branch : seen f x (revival f x) (input (if f x then [false] else P)) :=
  (unique _ _ _ (reached f x _ (Nat.le_refl _)) _ _).mpr ⟨rfl,(chose _ _).symm⟩

theorem exhausted (e : f x=true) : seen f x (endAt f x) [] ∧
    time f x (endAt f x)<due f x ∧ Watched.Control.First (row f x) (due f x) := by
  obtain ⟨g,m⟩ := empty f x e
  exact ⟨(unique _ _ _ g _ _).mpr ⟨rfl,m.symm⟩,completion _ _ e,report _ _ e⟩

theorem recurrence (e : f x=false) (j : Nat) :
    seen f x (shift x+GuardTrack.schedule P (expanded f x) (height x.length+2+j*2)) (input P) ∧
      ∀ t, ¬Watched.alarm.fires (run (row f x) t) := by
  have g (i : Nat) : active f x i :=
    fun k _ r => Bool.false_ne_true (e.symm.trans ((accepts _ _).mp ⟨k,r⟩))
  refine ⟨(unique _ _ _ (g _) _ _).mpr ⟨rfl,?_⟩,quiet _ _ e⟩
  rw [actual,shifted,GuardTrack.runTo,Machine.advance,
    TrackSignal.choose P (expanded f x) _ _ (volume f x) (GuardTrack.get _ (volume f x)),
    selected,e,show Track.emit P (!false)=P from rfl,TrackSignal.repeats fixed]
  rfl

end Rule30.Copper.GuardAtlas
