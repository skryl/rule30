import Rule30.ForwardLoomHistoryReader

/-! A sharp radius for samples adjoining the rightmost one.
Every shorter such sample fails to distinguish the two branches
at the same ordinary tick. -/
namespace Rule30.SparseTag.History.Visit
open ForwardLoom.Duel (Layout)

theorem branch (m n t : Nat) :
    let a : Visit := ⟨m,n,true,t⟩
    let b : Visit := ⟨m,n,false,t⟩
    Rightmost a.row b.row (a.edge-↑(span a.size)) := by
  intro a b
  have g := different m n t
  have z := depth a.size
  have d : Layout.ridge program-↑(span a.size)=cut a.size := by
    unfold span Layout.ridge
    omega
  have l (i : Int) (h : cut a.size≤Layout.ridge program-i) :
      a.row (a.edge-i)=a.ray (Layout.ridge program-i) ∧
      b.row (a.edge-i)=b.ray (Layout.ridge program-i) := by
    have u := a.physical _ h
    have v := b.physical (Layout.ridge program-i) h
    rw [show Layout.ridge program-(Layout.ridge program-i)=i by omega] at u v
    exact ⟨u,v⟩
  constructor
  · obtain ⟨u,v⟩ := l (↑(span a.size)) (by omega)
    rw [u,v,d]
    exact g.1
  intro i hi
  obtain ⟨u,v⟩ := l (a.edge-i) (by omega)
  rw [show a.edge-(a.edge-i)=i by omega] at u v
  rw [u,v]
  exact g.2 _ (by change cut a.size<_;omega)

theorem shorter {x y : Row} {r : Int} {p : Nat} (q : Nat)
    (h : Rightmost x y (r-↑p)) :
    sample x r q=sample y r q ↔ q≤p := by
  constructor
  · intro e
    apply Nat.le_of_not_lt
    intro l
    have g := atSample x r l
    rw [e,atSample _ _ l] at g
    exact h.1 (Option.some.inj g).symm
  intro l
  unfold sample
  congr 1
  funext i
  exact h.2 _ (by have := i.isLt;omega)

theorem minimum (m n t q : Nat) :
    let a : Visit := ⟨m,n,true,t⟩
    let b : Visit := ⟨m,n,false,t⟩
    sample a.row a.edge q=sample b.row b.edge q ↔ q≤span a.size := by
  intro a b
  exact shorter (r:=a.edge) (p:=span a.size) q (branch m n t)

end Rule30.SparseTag.History.Visit
