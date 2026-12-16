import Rule30.MarchChoiceVisit

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

open Rule30.Penta.Counter (Program)
open Rule30.Penta.Triad (Token toggle emit alert)
variable {Q : Type}

/-! The two physical implementations give the same three children,
the same report and the same entry carry on every supplied slot. -/
variable (p : Program Q) (r : Nat → Probe Q) (w : Nat) (u : Nat → Slot Q) (q : Bool)

def raw (s : Script) (q : Bool) (n k : Nat) :=
  run (board s q n) (2166+2992*k) (-991-1372*↑k)

theorem paired (s : Script) (q : Bool) (l : k<n) :
    raw s q n k=receive s q k :=
  (live s q l).trans (wire s q k).symm

theorem data (j : Nat) (h : k<w) :
    receive (visit p r w u) q (start w j+k)=
      (r k).bit (child p (status p u q j) (u j) (r k).index) := by
  rw [wire,held p r w u q j (by omega),bridge,atData p r w u h]
  exact (check _ _ _ _).1

theorem report (j : Nat) :
    receive (visit p r w u) q (start w j+w)=(stop p (u j) && !(status p u q j)) := by
  rw [wire,held p r w u q j (by omega),bridge,atEnd]
  exact (complete _ _ _).1

theorem emitted (l : j<n) (h : k<w) :
    raw (visit p r w u) q (start w n) (start w j+k)=
      (r k).bit (child p (status p u q j) (u j) (r k).index) := by
  have e := Nat.mul_le_mul_left (w+1) (show j+1≤n by omega)
  rw [Nat.mul_succ] at e
  rw [paired _ _ (by unfold start;omega),data p r w u q j h]

theorem alarm (l : j<n) :
    raw (visit p r w u) q (start w n) (start w j+w)=
      (stop p (u j) && !(status p u q j)) := by
  have e := Nat.mul_le_mul_left (w+1) (show j+1≤n by omega)
  rw [Nat.mul_succ] at e
  rw [paired _ _ (by unfold start;omega),report]

theorem bank (l : j<n) (i : Fin 3) (t : Slot Q)
    (h : ∃k,k<w ∧ (r k).index=i ∧ ∀x,(r k).bit x=true ↔ x=t) :
    ∃k,k<w ∧ (raw (visit p r w u) q (start w n) (start w j+k)=true ↔
      child p (status p u q j) (u j) i=t) := by
  obtain ⟨k,c,d,e⟩ := h
  refine ⟨k,c,?_⟩
  rw [emitted p r w u q l c,d]
  exact e _

end Rule30.MovingReel.March.Choice
