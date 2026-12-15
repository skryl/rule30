import Rule30.WatchHeadCanalSquareWord

/-! For every finite automaton a common block length makes all
positive multiples of any word induce the same state transition. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count)

variable {S : Type} {step : S → Bool → S}
def Same (step : S → Bool → S) (x y : Bits) :=
  ∀u,x.foldl step u=y.foldl step u

theorem Same.still (w : Bits) : Same step w w := fun _ => rfl

theorem Same.swap {x y : Bits} (a : Same step x y) : Same step y x :=
  fun _ => (a _).symm

theorem Same.via {x y z : Bits} (a : Same step x y) (b : Same step y z) : Same step x z :=
  fun _ => (a _).trans (b _)

theorem Same.cat {x y a b : Bits} (e : Same step x y) (f : Same step a b) :
    Same step (x++a) (y++b) := by
  intro u
  rw [List.foldl_append,List.foldl_append,e u,f _]

theorem Same.repeat {x y : Bits} (e : Same step x y) (k : Nat) :
    Same step (copies x k) (copies y k) := by
  induction k with
  | zero => exact Same.still _
  | succ k ih => exact e.cat ih

def multiple : Nat → Nat
  | 0 => 1
  | k+1 => multiple k*(k+1)

theorem positive (k : Nat) : 0<multiple k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ _ ih => exact Nat.mul_pos ih (Nat.zero_lt_succ _)

theorem divides {p k : Nat} (h : 0<p) (a : p≤k) : p∣multiple k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : p=k+1
    · rw [l,multiple];exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

def Stable (step : S → Bool → S) (d : Nat) :=
  ∀w : Bits,∀r : Nat,0<r → Same step (copies w (r*d)) (copies w d)

variable (s : Count S) (op : S → Bool → S) (u : S) (w : Bits)

theorem cycle :
    ∃i j : Nat,i<j ∧ j≤s.size ∧ (copies w i).foldl op u=(copies w j).foldl op u := by
  apply Classical.byContradiction
  intro e
  suffices s.size+1≤s.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers
    (fun i => s.index ((copies w i).foldl op u)) _ _ (fun _ _ => s.below _)
  intro i j a b f
  have q := s.distinct _ _ f
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (e ⟨i,j,l,by omega,q⟩)
  · exact l
  exact False.elim (e ⟨j,i,l,by omega,q.symm⟩)

include s in
theorem stabilize (d : Nat) (a : s.size≤d) (h : multiple s.size∣d) : Stable op d := by
  intro y r hr x
  obtain ⟨i,j,l,b,f⟩ := cycle s op x y
  have e (k : Nat) (u : i≤k) :
      (copies y (k+(j-i))).foldl op x=(copies y k).foldl op x := by
    rw [show k+(j-i)=j+(k-i) by omega,join,List.foldl_append,←f,←List.foldl_append,
      ←join,Nat.add_sub_of_le u]
  have g (m : Nat) :
      (copies y (d+m*(j-i))).foldl op x=(copies y d).foldl op x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,e _ (by omega),ih]
  obtain ⟨z,hz⟩ := Nat.dvd_trans (divides (p:=j-i) (by omega) (by omega)) h
  have t : r*d=d+((r-1)*z)*(j-i) := by
    rw [Nat.mul_assoc,Nat.mul_comm z,←hz,Nat.sub_mul,Nat.one_mul]
    exact (Nat.add_sub_of_le (Nat.le_mul_of_pos_left d hr)).symm
  rw [t]
  exact g _

end Rule30.SparseTag.Square
