import Rule30.PentaKeelWalk

/-! One pass through all ranks. Each pair compares cells on a single
ray. Carry the last ray into the next search, with no eastern reset. -/
namespace Rule30.Penta.Keel
open Sail (panel ray)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def mark (s r : Nat) := panel.stream s (panel.tap r)

variable (p : CTS.Program) {s r i j : Nat} {v : Word} {f : Bool}
local notation "X" => panel.stream s

theorem pair (a : state p X i=probe j r v f) (b : j≤panel.distance r) :
    state p X (i+1)=probe j r v f (some (X (ray j))) ∧
    sample p X (i+1)=panel.stream (s+2^r) (ray j) := by
  have y := value p a (show (probe j r v f).j≤panel.distance (probe j r v f).r from b)
  rw [show phase (probe j r v f)=0 from rfl,Nat.add_zero] at y
  have h : state p X (i+1)=probe j r v f (some (X (ray j))) := by
    rw [next p X a rfl,y];rfl
  refine ⟨h,?_⟩
  rw [value p h b,show phase (probe j r v f (some (X (ray j))))=2^r from rfl]
  rfl

theorem miss (a : state p X i=probe j r v f) (b : j<panel.distance r) :
    state p X (i+2)=probe (j+1) r v f := by
  obtain ⟨h,y⟩ := pair p a (Nat.le_of_lt b)
  have d : panel.tap r<ray j := by rw [←where_at,ray,ray];omega
  have g := panel.periodic s r 1 _ d
  rw [Nat.mul_one] at g
  rw [next p X h rfl,y,g]
  simp only [action,probe,if_true]

theorem found (a : state p X i=probe (panel.distance r) r v f) :
    state p X (i+2)=commit (probe (panel.distance r) r v f) f (mark s r) := by
  obtain ⟨h,y⟩ := pair p a (Nat.le_refl _)
  rw [where_at] at h y
  have g := panel.stride s r 1
  rw [Nat.mul_one,decide_eq_true (by decide : 1%2=1),Bool.xor_true] at g
  rw [next p X h rfl,y,g]
  have d : X (panel.tap r)≠(!X (panel.tap r)) := by cases X (panel.tap r) <;> decide
  simp only [action,probe,if_neg d]
  rfl

theorem cross (a : state p X i=probe j r v f) (k : Nat) (b : j+k≤panel.distance r) :
    state p X (i+2*k)=probe (j+k) r v f := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [show i+2*(k+1)=i+2*k+2 by omega]
    exact miss p (ih (by omega)) (show j+k<panel.distance r by omega)

def endAt (i j r : Nat) := i+2*(panel.distance r-j)+2

theorem advance (a : state p X i=probe j r v f) (b : j≤panel.distance r) :
    state p X (endAt i j r)=commit (probe (panel.distance r) r v f) f (mark s r) := by
  have h := cross p a (panel.distance r-j) (by omega)
  rw [Nat.add_sub_of_le b] at h
  exact found p h

end Rule30.Penta.Keel
