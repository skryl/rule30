import Rule30.DoubleTapeRemoteBeatVertical
import Rule30.DoubleTapeRemoteEdit

/-! These detectors work on the existing unmodified input, at sites
6 through 10 or only 6. Neither test consults a clock or schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open HiddenTile
open Pent.Rewrite (Pass active)
open Pent.Rewrite.Report renaming duration → ticks

def small : Detector := ⟨6,[false,false,true,false,false],by decide⟩
def snap (y : Row) (t : Nat) := small.fires (run y t)
def vertical (y : Row) (t : Nat) := matchAt (shift y 6) t
def firstAt (r : Nat → Prop) (t : Nat) := r t ∧ ∀ u<t,¬r u

theorem snapshot (y : Row) (t : Nat) : snap y t ↔ Elm.detector.fires (run (shift y 6) t) := by
  rw [snap,translated]
  constructor
  · intro h i
    have a := h i
    simp only [Elm.detector,small,shift,Int.zero_add,Int.add_comm 6] at a ⊢
    exact a
  intro h i
  have a := h i
  simp only [Elm.detector,small,shift,Int.zero_add,Int.add_comm 6] at a ⊢
  exact a

variable {x : Row} {T m : Nat} {q : Bool}

theorem spatial (h : Terminal x T q) (large : index T≤m) (t : Nat) :
    firstAt (snap (shift x (site m))) t ↔ t=date T m-40 ∧ q=false := by
  have g := result h large
  have f (u : Nat) (l : q=false → u≤date T m-40) :
      snap (shift x (site m)) u ↔ u=date T m-40 ∧ q=false := by
    have a : shift (shift x (site m)) 6=column x m := by
      funext i;rw [column,shift,shift,shift];congr 1;omega
    rw [snapshot,a,g.word u l]
  constructor
  · rintro ⟨e,r⟩
    apply (f t _).mp e
    intro a
    exact Nat.le_of_not_lt (fun z => r _ z ((f _ (by omega)).mpr ⟨rfl,a⟩))
  rintro ⟨rfl,rfl⟩
  exact ⟨(f _ (by omega)).mpr ⟨rfl,rfl⟩,fun u l a => absurd ((f u (by omega)).mp a).1 (by omega)⟩

theorem single (h : Terminal x T q) (large : index T≤m) (t : Nat) :
    firstAt (vertical (shift x (site m))) t ↔ t=date T m-18 ∧ q=false := by
  have a : shift (shift x (site m)) 6=column x m := by
    funext i;rw [column,shift,shift,shift];congr 1;omega
  have g := result h large
  unfold firstAt vertical
  rw [a]
  constructor
  · rintro ⟨e,r⟩
    have b : q=false := Classical.byContradiction fun v => g.absent (fun z => (v z).elim) e
    subst q
    have l : date T m-18≤t := Nat.le_of_not_lt (fun l => g.absent (fun _ => l) e)
    exact ⟨Nat.le_antisymm (Nat.le_of_not_lt (fun z => r _ z g.hear)) l,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨g.hear,fun u l => g.absent (fun _ => l)⟩

theorem train (ps : List Pass) (q : Pent.State) (t : Nat) :
    (firstAt (snap (input ps q)) t ↔ t=delay ps-40 ∧ Pent.Rewrite.Report.result ps q=0) ∧
    (firstAt (vertical (input ps q)) t ↔ t=delay ps-18 ∧ Pent.Rewrite.Report.result ps q=0) := by
  rw [input,spatial (terminal ps q) (Nat.le_refl _),single (terminal ps q) (Nat.le_refl _)]
  simp [active,delay]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
