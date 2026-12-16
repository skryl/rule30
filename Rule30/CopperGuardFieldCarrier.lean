import Rule30.CopperGuardFieldTimeBound
import Rule30.WatchHeadCanalNeedleReject
/-!
The computed OR is read at its genuine command and delivered
to the common station on the same moving tap. A one-cell launch
intervention rules out every parse with the old head and changes
the contact. No edit is used to run the computation.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)

def issue (x y : Word) := date x y (command x y)
def lag (x y : Word) := T x.length y.length-issue x y
def cell (x y : Word) := (rig x.length y.length).emitter (command x y) (issue x y)
def flipAt (x y : Word) := Copper.flip (run (row x y) (issue x y)) (cell x y)
def changedView (x y : Word) : Row := fun i =>
  flipAt x y (i-(rig x.length y.length).station+↑(issue x y))

variable (x y : Word)

theorem head : ∃ v : Word, tape x y (command x y)=flag x::v := by
  obtain ⟨v,h,_⟩ := out x y 0 (by omega)
  exact ⟨v,h⟩

theorem liveHead : Access x y (command x y) :=
  early _ _ _ (by have := ready x y;omega)

theorem movie (d : Nat) :
    (rig x.length y.length).sample (code x y) (command x y) d=
      ((rig x.length y.length).reference (command x y) d ^^ (!flag x)) := by
  obtain ⟨v,e⟩ := head x y
  exact (rig x.length y.length).movie (code x y) _ (liveHead x y)
    (Nat.le_refl _) (flag x) v e d

theorem literal : run (row x y) (issue x y) (cell x y)=flag x := by
  have f := movie x y 0
  have h : (rig x.length y.length).reference (command x y) 0=true :=
    (rig x.length y.length).oriented
  rw [h,show ∀ b : Bool, (true ^^ (!b))=b by decide,Rail.sample,Nat.add_zero] at f
  unfold row cell issue date
  exact f

theorem ordered : issue x y<T x.length y.length :=
  before x y _ (by have := ready x y;omega)

theorem arrives : issue x y+lag x y=T x.length y.length :=
  Nat.add_sub_of_le (Nat.le_of_lt (ordered x y))

theorem carried :
    (rig x.length y.length).sample (code x y) (command x y) (lag x y)=flag x :=
  ((rig x.length y.length).contact (code x y) _ (arrives x y)).trans (value _ _)

theorem aligned :
    (rig x.length y.length).reference (command x y) (lag x y)=true := by
  have h := movie x y (lag x y)
  rw [carried] at h
  exact (show ∀ a b : Bool, b=(a ^^ (!b)) → a=true by decide) _ _ h

theorem retained :
    Rightmost (run (flipAt x y) (lag x y))
      (run (row x y) (T x.length y.length)) (rig x.length y.length).origin :=
  (rig x.length y.length).retained (code x y) (lag x y) (arrives x y)

theorem toggled :
    run (flipAt x y) (lag x y) (rig x.length y.length).origin=(!flag x) := by
  have h := Bool.eq_not_of_ne (retained x y).1
  rw [capture] at h
  exact h

theorem shifted :
    Rightmost (changedView x y) ((board x y).row (launch x y (command x y)))
      ((board x y).tap (command x y+1)) := by
  have h : (board x y).tap (command x y+1)=
      (rig x.length y.length).clock.tap (command x y+1) :=
    (rig x.length y.length).tap (code x y) _ (Nat.le_refl _)
  rw [h]
  constructor
  · rw [changedView,flipAt,cell,Rail.emitter,Copper.flip,if_pos rfl,physical]
    unfold issue
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro i l
  rw [changedView,flipAt,cell,Rail.emitter,Copper.flip,if_neg (by omega),physical]
  rfl

theorem rejected (b k : Nat) (v : Word) :
    ¬Queue.Binary.parse (board x y) b (changedView x y) k (flag x::v)=true := by
  obtain ⟨u,e⟩ := head x y
  have h := absolute x y _ (liveHead x y)
  rw [e] at h
  exact Queue.Binary.noHead (c:=board x y) (n:=launch x y (command x y))
    (j:=command x y) (b:=b) (head:=flag x) (v:=u) h (shifted x y) k v

end Rule30.Copper.GuardField
