import Rule30.ForwardLoomHistoryOverlap

/-! A candidate can be checked against a finite interval ending
at a supplied rightmost one. Testing uses only the candidate's
own width, even before we know the actual input length. -/
namespace Rule30.SparseTag.History.Visit
open ForwardLoom.Duel (Layout)

def passes (r : Int) (x : Bits) (v : Visit) :=
  v.edge==r && decide (span v.size<x.length) &&
    (let z := v.reference
     (List.range (span v.size+1)).all fun i => x[i]?==some (z.testBit (span v.size-i)))

variable {r : Int} {x : Bits} {v w : Visit}

theorem accepts : passes r x v=true ↔ v.edge=r ∧ span v.size<x.length ∧
    ∀ i≤span v.size,x[i]?=some (v.ray (Layout.ridge program-↑i)) := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun a => by rw [v.predicted i a]

theorem comparable (a : passes r x v=true) (b : passes r x w=true) : v=w := by
  obtain ⟨e,_,c⟩ := accepts.mp a
  obtain ⟨f,_,d⟩ := accepts.mp b
  apply Overlap.unique
  refine ⟨e.trans f.symm,?_⟩
  intro i hi hj
  by_cases l : Layout.ridge program<i
  · rw [v.above _ l,w.above _ l]
  have y := c (Layout.ridge program-i).toNat (by unfold span;omega)
  rw [d _ (by unfold span;omega),show Layout.ridge program-↑(Layout.ridge program-i).toNat=i
    by omega] at y
  exact (Option.some.inj y).symm

theorem shrunk (h : passes v.edge (sample v.row v.edge q) w=true) : w=v := by
  obtain ⟨e,l,d⟩ := accepts.mp h
  rw [sample,List.length_ofFn] at l
  apply Overlap.unique
  refine ⟨e,?_⟩
  intro i hi hj
  by_cases a : Layout.ridge program<i
  · rw [w.above _ a,v.above _ a]
  have k : (Layout.ridge program-i).toNat≤span w.size := by unfold span;omega
  have y := d _ k
  rw [atSample _ _ (by omega),show Layout.ridge program-↑(Layout.ridge program-i).toNat=i by omega,
    show v.edge-↑(Layout.ridge program-i).toNat=v.edge-(Layout.ridge program-i) by omega,
    v.physical i hj] at y
  exact (Option.some.inj y).symm

theorem check (v w : Visit) (q : Nat) :
    passes v.edge (sample v.row v.edge q) w=true ↔ w=v ∧ span v.size<q := by
  constructor
  · intro h
    have b := shrunk h
    subst w
    have l := (accepts.mp h).2.1
    rw [sample,List.length_ofFn] at l
    exact ⟨rfl,l⟩
  rintro ⟨rfl,l⟩
  refine accepts.mpr ⟨rfl,by rw [sample,List.length_ofFn];exact l,?_⟩
  intro i hi
  have g := depth w.size
  have a : cut w.size≤Layout.ridge program-↑i := by
    unfold span Layout.ridge at *
    omega
  rw [atSample _ _ (by omega),←w.physical _ a]
  rw [show w.edge-(Layout.ridge program-(Layout.ridge program-↑i))=w.edge-↑i by omega]

end Rule30.SparseTag.History.Visit
