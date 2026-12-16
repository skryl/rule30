import Rule30.MovingReelSpindleTape

/-!
Every input size gives an explicit frame and patch bound. The number
of letters in a bank need not equal its number of active tokens.
-/
namespace Rule30.MovingReel.Spindle
open DoubleRelay.Bobbin
open Track (kind)
open Track.Twin
open Weave.Counter (Program)
open Spool (Frames alphabet edge)

variable {Q : Type} (P : Program Q)

def budget (n : Nat) := n*n+14*n+8

theorem limit (w : List (Cell Q)) : (left w).length≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih => cases x <;> simp [left,ih]

theorem cost (w : List (Cell Q)) :
    (pairs (controller P) (left w)).length≤w.length*w.length := by
  have a := Nat.le_trans (List.length_filter_le (controller P).flag (left w)) (limit w)
  simp only [pairs,delay,List.length_replicate]
  exact Nat.mul_le_mul a a

theorem space (w : List (Cell Q)) :
    (finish (lead w++route P w)).length≤budget w.length := by
  have a : ∀ x,(token (controller P) x).length≤10 := by
    intro x
    simp only [token,List.length_append,shift]
    split <;> exact (by change _≤10;simp [lanes,quad])
  have b : ∀ x,(plain (controller P) x).length≤8 := fun _=>Nat.le_refl 8
  have k := Spool.sum _ a w
  have t := Spool.sum _ b w
  have d := cost P w
  rw [finish,List.length_append,List.length_map,List.length_append,arity,budget]
  rw [route]
  cases kind (controller P) w <;> simp only [List.length_cons,List.length_nil,
    List.length_append] <;> omega

variable {m : Nat} (p : Program (Fin m))

def pass (w : List (Cell (Fin m))) := install (symbols m) w (route p w)

theorem finite (w : List (Cell (Fin m))) (j : Int)
    (l : j<edge (alphabet (symbols m)) (budget w.length) ∨ -17<j) :
    pass p w j=Rotor.Front.Pair.Compass.Queue.Flare.bit (246+j) := by
  apply Spool.finite
  have h := Nat.mul_le_mul_left (Spool.width (alphabet (symbols m))) (space p w)
  unfold edge at *
  omega

end Rule30.MovingReel.Spindle
