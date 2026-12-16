import Rule30.TrackLyricQuiet

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

def width (P : CTS.Program) := ((List.ofFn P.rules).map List.length).foldr Nat.max 0
def offset (P : CTS.Program) (u : Word) := width P+u.length
def slot (P : CTS.Program) (u : Word) (k : Nat) := offset P u+k

def Z (P : CTS.Program) (u : Word) (k : Nat) :=
  launch (6*index (slot P u k)) (line P u k)

theorem maxOf {n : Nat} {v : List Nat} (a : n∈v) : n≤v.foldr Nat.max 0 := by
  induction v with
  | nil => contradiction
  | cons x v ih =>
    rw [List.mem_cons] at a
    rw [List.foldr_cons]
    rcases a with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem appendBound (P : CTS.Program) (k : Nat) (b : Bool) :
    (Queue.production P (3*k) b).length≤width P := by
  cases b
  · exact Nat.zero_le _
  exact maxOf (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨Queue.phase P (3*k),rfl⟩,rfl⟩)

variable {P : CTS.Program} {u : Word} (q : Ongoing P u)

include q in
theorem linear (k : Nat) : (line P u k).length≤u.length+width P*k := by
  induction k with
  | zero => simp [line,config] <;> exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil (q k)
    rw [ForwardLoom.Spur.Walker.symbols _ _ _ b t e,List.length_append,Nat.mul_succ]
    rw [e,List.length_cons] at ih
    have := appendBound P k b
    omega

include q in
theorem fits (k : Nat) :
    (line P u k).length≤slot P u k*slot P u k+slot P u k := by
  have a := linear q k
  have b := Nat.mul_le_mul (show width P≤slot P u k by unfold slot offset;omega)
    (show k≤slot P u k by unfold slot;omega)
  have y : u.length≤slot P u k := by unfold slot offset;omega
  omega

include q in
theorem lower (k : Nat) : 5*span (slot P u k)≤beginAt (Z P u k) := by
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil (q k)
  rw [beginAt,Z,e,Queue.formula,Queue.body,span,period,rank,
    Nat.mul_left_comm 5 S,Nat.mul_comm 5]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

include q in
theorem upper (k : Nat) : 2^48*beginAt (Z P u k)≤span (slot P u k+1) := by
  let r := slot P u k
  have a : beginAt (Z P u k)≤span r*2^(3*(r*r+r)) := by
    rw [beginAt,Z,Queue.formula,span,period,rank,Nat.mul_assoc S]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_trans (Queue.bounded _) (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (fits q k)))))
  rw [Nat.mul_comm];exact Nat.le_trans (Nat.mul_le_mul_right _ a) (scaleUp _)

end Rule30.TrackLyric
