import Rule30.DoubleRelayBobbinTrackMirrorCounter

/-! Moving a payload deeper into a zero-padded frame can only increase its Queue body. The proof is independent of the payload, including the compiler's large shared program. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

/-- Weak order is preserved by concatenation at a common boundary. -/
def Fits (u v : Word) := u.length=v.length ∧ Queue.body u≤Queue.body v

namespace Fits

variable {u v w z : Word}

theorem refl (u : Word) : Fits u u := ⟨rfl,Nat.le_refl _⟩

theorem trans (a : Fits u v) (b : Fits v w) : Fits u w :=
  ⟨a.1.trans b.1,Nat.le_trans a.2 b.2⟩

theorem join (a : Fits u v) (b : Fits w z) : Fits (u++w) (v++z) := by
  constructor
  · rw [List.length_append,List.length_append,a.1,b.1]
  rw [Queue.append,Queue.append,a.1]
  exact Nat.add_le_add a.2 (Nat.mul_le_mul_left _ b.2)

theorem left (a : Fits u v) (w : Word) : Fits (w++u) (w++v) := (refl _).join a

theorem right (a : Fits u v) (w : Word) : Fits (u++w) (v++w) := a.join (refl _)

end Fits

theorem encoded_append (u v : Word) :
    Weave.input (u++v)=Weave.input u++Weave.input v :=
  List.flatMap_append

/-- A high in position one instead of position zero has higher
base-eight value. The adjacent transposition moves this difference to
a more significant record. -/
theorem rotate (w : Word) :
    Fits (Weave.input (w++[false])) (Weave.input ([false]++w)) := by
  induction w with
  | nil => exact Fits.refl _
  | cons b w ih =>
    have e : Fits (Weave.input [b,false]) (Weave.input [false,b]) := by
      unfold Fits
      cases b <;> decide
    rw [encoded_append,encoded_append] at ih
    change Fits (Weave.input ([b]++(w++[false]))) (Weave.input ([false,b]++w))
    rw [encoded_append,encoded_append,encoded_append]
    have h := ih.left (Weave.input [b])
    rw [←List.append_assoc (Weave.input [b]) (Weave.input [false])] at h
    rw [←encoded_append [b] [false]] at h
    exact h.trans (e.right (Weave.input w))

theorem shift (w : Word) (k : Nat) :
    Fits (Weave.input (w++Z k)) (Weave.input (Z k++w)) := by
  induction k with
  | zero => simp [Z,Fits]
  | succ k ih =>
    rw [Z_add,List.append_assoc,←List.append_assoc w,encoded_append,
      encoded_append (Z k),encoded_append (Z 1) w]
    rw [encoded_append,encoded_append] at ih
    have e := ih.right (Weave.input (Z 1))
    rw [List.append_assoc (Weave.input (Z k))] at e
    rw [encoded_append w]
    exact e.trans (by
      have a := rotate w
      rw [encoded_append,encoded_append] at a
      exact a.left _)

theorem translate (P : Word) {a b L : Nat} (g : a≤b) (h : b≤L) :
    Fits (Weave.input (frame P a L)) (Weave.input (frame P b L)) := by
  have d : Z b=Z a++Z (b-a) := by rw [←Z_add,Nat.add_sub_of_le g]
  rw [frame,frame,show L-a=(b-a)+(L-b) by omega,Z_add,d,
    ←List.append_assoc, List.append_assoc (Z a) P, List.append_assoc (Z a) (Z (b-a))]
  simp only [encoded_append]
  have e := shift P (b-a)
  rw [encoded_append,encoded_append] at e
  exact (e.left _).right _

end Rule30.DoubleRelay.Bobbin.Track.Mirror
