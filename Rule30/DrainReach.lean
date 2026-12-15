import Rule30.DrainBatch

/-! The marked event is tested at every source instruction. The compiled
run is tested at every binary pop. A source queue that goes empty
without a mark is included in the nonhalting direction. -/
namespace Rule30.Drain
open Plan (Target)
open Machine (Route path)
open CTS (next Config)
variable (p : Target)

theorem plus (c : Config p.prog) (n k : Nat) :
    iterateSource next c (n+k)=iterateSource next (iterateSource next c n) k := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (next c)

theorem live (q : p.Phase) (v : Tape) (n : Nat)
    (g : p.marked (iterateSource next (source p q v) n)) : 0<(bits v).length := by
  by_cases e : bits v=[]
  · have f : iterateSource next (source p q v) n=source p q v := by
      simp only [source,e]
      clear g
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rw [f] at g
    simp [source,e,Target.marked] at g
  exact Nat.pos_of_ne_zero fun h => e (List.length_eq_zero_iff.mp h)

theorem finish (q : p.Phase) (v : Tape) (h : Sized v)
    (g : Halts next p.marked (source p q v)) :
    Route (state p q .compute v) (machine p).terminal := by
  obtain ⟨n,g⟩ := g
  induction n using Nat.strongRecOn generalizing q v with
  | ind n ih =>
    rcases batch p q v h with ⟨_,r⟩ | ⟨e,j,u,k,a,d⟩
    · exact r
    have b : (bits v).length≤n := Nat.le_of_not_lt (fun w => e ⟨n,w,g⟩)
    have l := live p q v n g
    apply d.join
    refine ih (n-(bits v).length) (by omega) j u k ?_
    rw [←a,←plus,Nat.add_sub_of_le b]
    exact g

theorem silent (q : p.Phase) (v : Tape) (h : Sized v)
    (g : ¬Halts next p.marked (source p q v)) (n : Nat) :
    Machine.quiet (path (state p q .compute v) n) := by
  induction n using Nat.strongRecOn generalizing q v with
  | ind n ih =>
    rcases batch p q v h with ⟨⟨i,_,r⟩,_⟩ | ⟨_,j,u,k,a,m,t,d⟩
    · exact False.elim (g ⟨i,r⟩)
    by_cases b : n<m
    · exact d.earlier n b
    rw [show n=m+(n-m) by omega,Machine.split,d.final]
    apply ih _ (by omega) j u k
    rintro ⟨i,f⟩
    apply g
    refine ⟨(bits v).length+i,?_⟩
    rw [plus,a]
    exact f

theorem equivalence (q : p.Phase) (v : Tape) (h : Sized v) :
    Halts next p.marked (source p q v) ↔ (machine p).Stops (.compute,q) v := by
  constructor
  · intro f
    obtain ⟨n,_,r⟩ := finish p q v h f
    apply Machine.singleton.mp
    refine ⟨n,?_⟩
    change (path (state p q .compute v) n).tape=[true]
    rw [r.final]
    rfl
  intro g
  obtain ⟨n,f⟩ := Machine.exhaustion.mpr g
  exact Classical.byContradiction fun e => (silent p q v h e n).1 f

end Rule30.Drain
