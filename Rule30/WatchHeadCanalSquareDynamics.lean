import Rule30.WatchHeadCanalSquareVeto

/-! Every trial uses its own physical pair. The high survives
through every earlier check and is cleared at the exact missing
writer, with no possibility of a later false recovery. -/
namespace Rule30.SparseTag.Square.Pivot
open Cable.Duplex (act)
set_option maxRecDepth 4500

def register (n : Nat) (w : Bits) (k : Nat) := stage n w k (cell n k)

variable (n : Nat) (w : Bits) (k : Nat)

theorem startValue : register n w 0=signal n w := by
  simp only [register,stage,cell,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,
    Int.mul_zero,Int.sub_zero]
  exact contact n w

theorem move (l : k<count n) :
    let y := stage n w k
    let m := cell n k
    Cable.Duplex.read y m=pair n w k ∧
    run y 9 (m-7)=register n w (k+1) ∧
    register n w (k+1)=act (pair n w k) (register n w k) := by
  have g := List.take_append_drop k (trials n w)
  have v : k<(trials n w).length := by rw [fits];exact l
  rw [List.drop_eq_getElem_cons v,stageControl n w l] at g
  have f := observe n g.symm (List.length_take_of_le (Nat.le_of_lt v))
  have e : run (stage n w k) 9 (cell n k-7)=register n w (k+1) := by
    rw [register,stage,stage,←run_add,show time n+9*k+9=time n+9*(k+1) by omega,
      show cell n k-7=cell n (k+1) by unfold cell;omega]
  exact ⟨f.1,e,e.symm.trans f.2.2⟩

theorem intactRun (l : k≤count n) : register n (intact n) k=true := by
  induction k with
  | zero => rw [startValue,high]
  | succ k ih =>
    rw [(move n _ k (by omega)).2.2,usual n _ (.inl rfl),diagonal,ih (by omega)];rfl

theorem dropAt (i : Nat) (z : Bool) (h : i<n) (l : k≤count n) :
    register n (defect n i z) k=
      (signal n (defect n i z) && decide (k≤i+1)) := by
  induction k with
  | zero => rw [startValue,decide_eq_true (by omega),Bool.and_true]
  | succ k ih =>
    rw [(move n _ k (by omega)).2.2,usual n _ (.inr ⟨i,h,z,rfl⟩),pointwise n i z h,ih (by omega),act]
    by_cases u : k<i+1
    · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_true (by omega)]
      simp
    by_cases v : k=i+1
    · rw [decide_eq_false (by omega : ¬k≠i+1),decide_eq_false (by omega : ¬k+1≤i+1)]
      simp
    rw [decide_eq_false (by omega : ¬k≤i+1),decide_eq_false (by omega : ¬k+1≤i+1)]
    simp

theorem firstDrop (i : Nat) (z : Bool) (h : i<n)
    (v : signal n (defect n i z)=true) (l : k≤count n) :
    register n (defect n i z) k=true ↔ k≤i+1 := by
  rw [dropAt n k i z h l,v,Bool.true_and,decide_eq_true_eq]

theorem controlRun (l : k<count n) :
    let y := stage n (control n) k
    let m := cell n k
    let p := Cable.Duplex.read y m
    p.1=p.2 ∧ y m=false ∧ run y 9 (m-7)=false := by
  have d (v : Nat) (h : v<count n) :
      (pair n (control n) v).1=(pair n (control n) v).2 := by
    have f : Cable.Duplex.valid (trials n (control n))=true := selectedPass n
    rw [Cable.Duplex.valid,List.all_eq_true] at f
    exact beq_iff_eq.mp (f _ (List.mem_ofFn.mpr ⟨⟨v,h⟩,rfl⟩))
  have a (v : Nat) (h : v≤count n) : register n (control n) v=false := by
    induction v with
    | zero => rw [startValue];exact (low n).2
    | succ u ih =>
      rw [(move n _ u (by omega)).2.2,ih (by omega)];rfl
  have g := move n (control n) k l
  refine ⟨?_,a _ (by omega),g.2.1.trans (a _ (by omega))⟩
  dsimp only at *
  rw [g.1]
  exact d k l

end Rule30.SparseTag.Square.Pivot
