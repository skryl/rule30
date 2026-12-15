import Rule30.WatchHeadCanalBarsVeto

/-! Each additional check is on a pair of physical cells. Its
lower operand is also the site of the register nine ticks later. -/
namespace Rule30.SparseTag.Square.Bars
open Cable.Duplex (act)
open Pivot (domain)
set_option maxRecDepth 4500

def register (n : Nat) (xs w : Bits) (k : Nat) :=
  board n xs w k (cell n xs.length k)

variable (n : Nat) (xs w : Bits) (k : Nat)

theorem startValue (p : domain n w) : register n xs w 0=valueAt n xs w := by
  simp only [register,board,cell,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,
    Int.mul_zero,Int.sub_zero]
  exact observed n xs w p

theorem move (p : domain n w) (l : k<count n xs) :
    let y := board n xs w k
    let m := cell n xs.length k
    Cable.Duplex.read y m=pair n xs w k ∧
    run y 9 (m-7)=register n xs w (k+1) ∧
    register n xs w (k+1)=act (pair n xs w k) (register n xs w k) := by
  have g := List.take_append_drop k (trials n xs w)
  have v : k<(trials n xs w).length := by rw [length];exact l
  rw [List.drop_eq_getElem_cons v,atTrial n xs w k l] at g
  have f := observe n xs p g.symm (List.length_take_of_le (Nat.le_of_lt v))
  have e : run (board n xs w k) 9 (cell n xs.length k-7)=register n xs w (k+1) := by
    rw [register,board,board,←run_add,show contact n xs+9*k+9=contact n xs+9*(k+1) by omega,
      show cell n xs.length k-7=cell n xs.length (k+1) by unfold cell;omega]
  exact ⟨f.1,e,e.symm.trans f.2.2⟩

theorem intactRun (l : k≤count n xs) : register n xs (intact n) k=true := by
  have p : domain n (intact n) := .inl (.inl rfl)
  induction k with
  | zero => rw [startValue n xs _ p,valueAt,high]
  | succ k ih =>
    rw [(move n xs _ k p (by omega)).2.2,usual n xs _ (.inl rfl),diagonal,ih (by omega)]
    rfl

theorem dropAt (i : Nat) (z : Bool) (h : i<n) (l : k≤count n xs) :
    register n xs (defect n i z) k=
      (valueAt n xs (defect n i z) && decide (k≤i+1)) := by
  have p : domain n (defect n i z) := .inl (.inr ⟨i,h,z,rfl⟩)
  induction k with
  | zero => rw [startValue n xs _ p,decide_eq_true (by omega),Bool.and_true]
  | succ k ih =>
    rw [(move n xs _ k p (by omega)).2.2,usual n xs _ (.inr ⟨i,h,z,rfl⟩),
      pointwise n i z h,ih (by omega),act]
    by_cases u : k<i+1
    · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_true (by omega)]
      simp
    by_cases v : k=i+1
    · rw [decide_eq_false (by omega : ¬k≠i+1),decide_eq_false (by omega : ¬k+1≤i+1)]
      simp
    rw [decide_eq_false (by omega : ¬k≤i+1),decide_eq_false (by omega : ¬k+1≤i+1)]
    simp

theorem firstDrop (i : Nat) (z : Bool) (h : i<n)
    (v : valueAt n xs (defect n i z)=true) (l : k≤count n xs) :
    register n xs (defect n i z) k=true ↔ k≤i+1 := by
  rw [dropAt n xs k i z h l,v,Bool.true_and,decide_eq_true_eq]

theorem controlRun (l : k<count n xs) :
    let y := board n xs (control n xs) k
    let m := cell n xs.length k
    let p := Cable.Duplex.read y m
    p.1=p.2 ∧ y m=false ∧ run y 9 (m-7)=false := by
  have e (u : Nat) (h : u≤count n xs) : register n xs (control n xs) u=false := by
    induction u with
    | zero =>
      rw [startValue n xs _ (validControl n xs)]
      exact (low n xs.length (highs xs)).2
    | succ u ih =>
      rw [(move n xs _ u (validControl n xs) (by omega)).2.2,ih (by omega),act,Bool.false_and]
  obtain ⟨a,b,_⟩ := move n xs _ k (validControl n xs) l
  dsimp only
  rw [a,b,e _ (by omega)]
  refine ⟨?_,e _ (by omega),rfl⟩
  unfold pair control
  split
  · rw [Pivot.leftValue _ _ _ (by omega),rightValue _ _ _ _ (by omega)]
  rfl

end Rule30.SparseTag.Square.Bars
