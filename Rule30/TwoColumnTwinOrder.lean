import Rule30.TwoColumnTwinInput

/-!
The two late paths occur in X,Y order. This permits an implementation
that generates these trials directly without a search through prefixes.
-/
namespace Rule30.Two.Column.Path.Twin
open Reach
open Ray (Label)
open Paths (Move)
variable {q : Label 1} {b h : Nat}

private def first (w : Paths.Path 1) : Move := (w.headD (.wait,0)).1
private def sorted (v w : Paths.Path 1) := first v=.decY → first w≠.decX

private theorem order (q : Label 1) (h : Nat) : (Pool.pool q (h+1)).Pairwise sorted := by
  induction h with
  | zero =>
    rw [Pool.pool,Pool.pool]
    apply List.Pairwise.filter
    unfold sorted
    decide +kernel
  | succ h ih =>
    rw [Pool.pool]
    apply List.Pairwise.filter
    apply List.pairwise_flatMap.mpr
    have mark {u : Paths.Path 1} (g : u∈Pool.pool q (h+1)) (e : Paths.Edge 1) :
        first (u++[e])=first u := by
      have l := (Pool.sound g).1
      cases u with
      | nil => simp at l
      | cons => rfl
    constructor
    · intro u g
      apply List.Pairwise.imp_of_mem (R:=fun _ _ => True) _ (List.pairwise_of_forall (by simp))
      intro _ _ a b _
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      simp only [sorted,mark g]
      intro l
      rw [l]
      decide
    apply List.Pairwise.imp_of_mem _ ih
    intro u v a d f x e y l
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    simpa [sorted,mark a,mark d] using f

theorem late (q : Label 1) (v : h+1<b) :
    batch q b (h+2)=[xs q (other q) (h+1),ys q (other q) (h+1)] := by
  have n := two q v
  have r := both q v
  have d : (batch q b (h+2)).Pairwise sorted :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (order q _))
  have dis : xs q (other q) (h+1)≠ys q (other q) (h+1) := by
    simp [xs,ys,List.replicate_succ]
  have no : ¬sorted (ys q (other q) (h+1)) (xs q (other q) (h+1)) := by
    simp [sorted,first,xs,ys,List.replicate_succ]
  generalize batch q b (h+2)=u at *
  rcases u with _|⟨a,_|⟨c,_|⟨w,z⟩⟩⟩ <;> simp at n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with ⟨e|e,f|f⟩
  · exact False.elim (dis (e.trans f.symm))
  · rw [e,f]
  · rw [← e,← f] at d
    exact False.elim (no ((List.pairwise_cons.mp d).1 _ List.mem_cons_self))
  exact False.elim (dis (e.trans f.symm))

end Rule30.Two.Column.Path.Twin
