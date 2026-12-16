import Rule30.PentaTide

/-! After the complete literal input has been consumed, the next
binary command is a generated high exactly on the nonhalting branch.
Each subsequent sweep preserves the live compressed population. -/
namespace Rule30.Penta.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Word header raw nor)
open ForwardLoom.Bobbin.Fifo (scan)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable (P : Tape) (a b c : Bool) (w : Word) (k n : Nat)

theorem empty (h : Tail w) :
    (∃t,line (Binary.source P) (tape a b c w) t=[]) ↔ a=false ∧ b=false ∧ c=false := by
  obtain ⟨k,g⟩ := h
  rw [Binary.halt,read a b c w k g,drained]
  simp [count,and_assoc]

theorem first :
    (Binary.children P (state n k).ones).head?=some true ↔ 0<n := by
  cases n with
  | zero =>
    cases k with
    | zero => exact iff_of_false (by decide : (none : Option Bool) ≠ some true) (by decide)
    | succ k => exact iff_of_false (by decide : some false ≠ some true) (by decide)
  | succ n => exact iff_of_true rfl (Nat.succ_pos _)

theorem generated (h : Tail w) :
    (line (Binary.source P) (tape a b c w) (tape a b c w).length).head?=some true ↔
      0<count a b c := by
  obtain ⟨k,g⟩ := h
  have e := Binary.produced P (tape a b c w) 0
  rw [Nat.zero_add] at e
  change line _ _ (tape a b c w).length=Binary.children P (scan 0 (tape a b c w)).ones at e
  rw [e,read a b c w k g,first]

theorem population (h : Tail w) (j : Nat) :
    Binary.read P (tape a b c w) (Binary.stamp P (tape a b c w) (j+1))=
      state (count a b c) 0 := by
  obtain ⟨k,g⟩ := h
  rw [Binary.exact,read a b c w k g,stable]

theorem leading (h : Tail w) (j : Nat) :
    (line (Binary.source P) (tape a b c w)
      (Binary.stamp P (tape a b c w) (j+1))).head?=some true ↔ 0<count a b c := by
  cases j with
  | zero =>
    rw [Binary.stamp,Binary.stamp,Nat.zero_add]
    exact generated P a b c w h
  | succ j => rw [Binary.stamp,Binary.produced,population P a b c w h,first]

def group (e : Bool) : Word := List.replicate 5 [false,false,false,e,false] |>.flatten

def groups (z : Word) : Word := z.flatMap group

theorem tails (z : Word) : Tail (groups z) := by
  induction z with
  | nil => exact ⟨0,rfl⟩
  | cons b z ih =>
    obtain ⟨k,g⟩ := ih
    cases b
    · refine ⟨k,?_⟩
      rw [groups,List.flatMap_cons,scan.append]
      exact g
    refine ⟨k+1,?_⟩
    rw [groups,List.flatMap_cons,scan.append]
    change ForwardLoom.Bobbin.Fifo.pre _ (scan 0 (groups z))=_
    rw [g,Nat.mul_succ]
    rfl

theorem length (z : Word) : (groups z).length=25*z.length := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [groups,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
      show (group b).length=25 by rfl]
    unfold groups at ih
    omega

end Rule30.Penta.Tide
