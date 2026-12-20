import Rule30.TrackSpoolDuoPathMarkGate

/-! A display depends only on its finite row of raw values.
This version does not require a promise that the entire board
is unedited. Site indices use the same coordinates as Duo.display. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q code token)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 400000

def Slice (y : Row) (j : Nat) (z : Int) (q : Q) (w : Word) :=
  ∀i<w.length,(cross (code q) w).2[i]?=some (y (z-↑i+↑j))

namespace Slice
variable {y : Row} {j : Nat} {z : Int} {q d : Q} {u v : Word}

theorem head (h : Slice y j z q (u++v)) : Slice y j z q u := by
  intro i l
  have b := h i (by rw [List.length_append];omega)
  rw [Cross.join] at b
  dsimp only at b
  rwa [List.getElem?_append_left (by rwa [Cross.width])] at b

theorem jump (h : Slice y j z q (u++v)) (a : (cross (code q) u).1=code d) :
    Slice y j (z-↑u.length) d v := by
  intro i l
  have b := h (u.length+i) (by rw [List.length_append];omega)
  rw [Cross.join] at b
  dsimp only at b
  rwa [a,List.getElem?_append_right (by rw [Cross.width];omega),Cross.width,
    Nat.add_sub_cancel_left,Int.natCast_add,←Int.sub_sub] at b

variable {r i k m : Nat} {b : Bool}

theorem segmentAt (h : Slice y j z q (segment r b)) (l : i<r) :
    Slice y j (Quad.unitAt z i) q (Quad.tile b) := by
  induction i generalizing r z with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Quad.unitAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      exact head (v:=segment r b) h
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      have e := jump (v:=segment r b) h (Quad.neutral q b)
      rw [Quad.tileWidth] at e
      rw [show Quad.unitAt z (i+1)=Quad.unitAt (z-↑(304:Nat)) i by
        unfold Quad.unitAt;omega]
      exact ih e (by omega)

theorem index {js : List Nat} (h : Slice y j z q (field r m js))
    (l : js[k]?=some i) :
    Slice y j (locate z r k) q (segment r (decide (m=i))) := by
  induction js generalizing z k with
  | nil => contradiction
  | cons a js ih =>
    rw [field,List.flatMap_cons,←field] at h
    cases k
    · have d : a=i := by simpa using l
      subst a
      rw [locate,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      exact h.head
    rename_i k
    have e := h.jump (hold q r _)
    rw [segmentWidth] at e
    rw [show locate z r (k+1)=locate (z-↑(304*r:Nat)) r k by
      unfold locate;rw [Nat.mul_succ];omega]
    exact ih e l

theorem pairAt (h : Slice y j z q (Cross.fill (Quad.pair b) r)) (l : k<r) :
    Slice y j (Quad.pairAt z k) (Quad.turn q k) (token b) := by
  induction k generalizing r q z with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Quad.pairAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,Quad.turn]
      exact head (v:=token (!b)) (head (v:=Cross.fill (Quad.pair b) r) h)
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      have e := jump (v:=Cross.fill (Quad.pair b) r) h (Quad.pairNext q b)
      rw [Quad.pairWidth] at e
      rw [Quad.turn,show Quad.pairAt z (k+1)=Quad.pairAt (z-↑(76:Nat)) k by
        unfold Quad.pairAt;omega]
      exact ih e (by omega)

end Slice
end Rule30.TrackSpool.Duo.Twins.Path.Mark
