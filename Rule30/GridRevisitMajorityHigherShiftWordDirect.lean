import Rule30.GridRevisitMajorityHigherShiftWordLoad
import Rule30.GridRevisitMajorityHigherShiftWordWeightedSite
import Rule30.GridRevisitMajoritySignedZeroWordSite

/-!
Both literal launchers support the same tick-zero word loader.
The code fixes all of the designated payload sites before any
processor inputs are chosen. Those inputs remain independent.
-/
namespace Rule30.Grid.Revisit.Majority
open Higher.Shift.Word
open RingScan (Tape)
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Higher.Shift.Word.Weighted

def install (s : List Nat) (r : Nat) (v : List Job) (a : Tape) (w : List Bool) :=
  board s r w v a

theorem placed (s : List Nat) (r : Nat) (v : List Job) (a : Tape) :
    Placed (install s r v a) (time s) r v :=
  fun {_ _} e u=>location s a e u r v

theorem same (s : List Nat) (r : Nat) (v : List Job) (a d : Tape) :
    Same (install s r v a) (install s r v d) (time s) r v := by
  intro w k
  rw [←atLength (w:=w) _ _ _ _ rfl]
  apply common
  intro j l
  have q := (Selector.Weighted.contained (Lever.weights 1 s) (j:=j+1) (by simp [Lever.weights,l])).1
  unfold Layout.pin center site Layout.axis Lever.port address time
  omega

theorem loaded (s : List Nat) (r : Nat) (a : Tape) (n : Nat) (x : Tape) (i : Nat) :
    let G := install s r [] (fun _=>false)
    let w := encode G (time s) r [] n x
    let y := board s r w [] a
    (∀j<n,y (pin (time s) r [] n j)=x j) ∧
      (detector.fires (run y i) ↔ i=alarm (time s) r (List.replicate n false) [] ∧
       ((∃j,j<n ∧ baseline G (time s) r [] n j≠x j) ∨ 0<Selector.Weighted.total s a)) := by
  have h : Placed (install s r [] a) (time s) r [] := placed s r [] a
  have e := same s r [] a (fun _=>false)
  have g := h.read (b:=positive s a) e (fun w=>installed s r w [] a) n x i
  rw [positive,decide_eq_true_iff] at g
  exact ⟨(h.input e x n).2,g⟩

end Higher.Shift.Word.Weighted

namespace Signed.Zero.Word

def install (p : List Op) (r : Nat) (v : List Job) (a : Input) (w : List Bool) :=
  board p r w v a

theorem placed {p : List Op} {a : Input} (h : Safe p a 0) (r : Nat) (v : List Job) :
    Placed (install p r v a) (time p) r v :=
  fun {_ _} e u=>location h e u r v

theorem same (p : List Op) (r : Nat) (v : List Job) (a d : Input) :
    Same (install p r v a) (install p r v d) (time p) r v := by
  intro w k
  rw [←atLength (w:=w) _ _ _ _ rfl]
  apply common
  intro j
  have q := (Script.locate p j).1
  unfold Layout.pin center address time
  omega

theorem loaded {p : List Op} {a : Input} (d : Safe p a 0) (r : Nat) (n : Nat) (x : Tape) (i : Nat) :
    let G := install p r [] (fun _=>false)
    let w := encode G (time p) r [] n x
    let y := board p r w [] a
    (∀j<n,y (pin (time p) r [] n j)=x j) ∧
      (detector.fires (run y i) ↔ i=alarm (time p) r (List.replicate n false) [] ∧
       ((∃j,j<n ∧ baseline G (time p) r [] n j≠x j) ∨ 0<Layout.total p a)) := by
  have h : Placed (install p r [] a) (time p) r [] := placed d r []
  have e := same p r [] a (fun _=>false)
  have g := h.read (b:=positive p a) e (fun w=>installed d r w []) n x i
  rw [positive,decide_eq_true_iff] at g
  exact ⟨(h.input e x n).2,g⟩

end Signed.Zero.Word

end Rule30.Grid.Revisit.Majority
