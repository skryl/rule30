import Rule30.HiddenTileYewFree

/-! Each write has a computable address. Search just the finite
reservation of the remaining plan for its nearest altered cell. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Ruler (frame)

def find (x y : Row) : Nat → Int
  | 0 => 0
  | k+1 => let j := find x y k
    if j≠0 then j else if x (-↑(k+1:Nat))=y (-↑(k+1:Nat)) then 0 else -↑(k+1:Nat)

def fall (q : Card) (cs : List Bool) := frame (closed (ground q cs)) (wait (loc cs))
def tap (q : Card) (cs : List Bool) :=
  find (fall q cs) (closed (ground q cs)) (reserve (size cs.length))

variable {x y : Row} {q : Card} {cs : List Bool}

theorem find.bound (x y : Row) (k : Nat) :
    let j := find x y k
    (j=0 ∧ ∀i,-↑k≤i → i<0 → x i=y i) ∨ (-↑k≤j ∧ Edge x y j) := by
  induction k with
  | zero => exact Or.inl ⟨rfl,fun _ _ _ => by omega⟩
  | succ k ih =>
    dsimp only at ih
    rw [find]
    dsimp only
    rcases ih with ⟨e,h⟩|⟨e,h⟩
    · rw [if_neg (by omega)]
      split
      · refine Or.inl ⟨rfl,?_⟩
        intro i l u
        by_cases a : i= -↑(k+1:Nat)
        · rw [a];assumption
        exact h _ (by omega) u
      exact Or.inr ⟨by omega,by omega,by assumption,fun _ g f => h _ (by omega) f⟩
    rw [if_pos (by have := h.1;omega)]
    exact Or.inr ⟨by omega,h⟩

theorem tap.edge (q : Card) (cs : List Bool) :
    -↑(reserve (size cs.length))≤tap q cs ∧
    tap q cs< -1-↑(size cs.length) ∧
    Rightmost (fall q cs) (closed (ground q cs)) (tap q cs) := by
  have a : ∀i : Int,i≥ -1-↑(size cs.length) → fall q cs i=closed (ground q cs) i :=
    closed.clock _ _ (loc.ready cs)
  have f := find.bound (fall q cs) (closed (ground q cs)) (reserve (size cs.length))
  change (tap q cs=0 ∧ _) ∨ (-↑(reserve (size cs.length))≤tap q cs ∧
    Edge (fall q cs) (closed (ground q cs)) (tap q cs)) at f
  rcases f with ⟨_,h⟩|⟨l,u,r,e⟩
  · obtain ⟨i,m,d⟩ := (ground.clear q cs).moved (d:=wait (loc cs))
      (by unfold wait;omega)
    exfalso
    apply d
    by_cases v : i<0
    · exact h i (by have := early.small cs;unfold reserve;unfold loc at *;omega) v
    exact a i (by omega)
  refine ⟨l,Classical.byContradiction (fun z => r (a _ (by omega))),r,?_⟩
  intro i h
  by_cases v : i<0
  · exact e _ h v
  exact a i (by omega)

theorem tap.change (a : Armed x true (loc cs) (reserve (size cs.length)) (ground q cs))
    (f : Armed y false (loc cs) (reserve (size cs.length)) (ground q cs)) :
    Edge (dock x (loc cs) true) (dock y (loc cs) false) (tap q cs) := by
  obtain ⟨l,h,r,g⟩ := tap.edge q cs
  refine ⟨by omega,?_,?_⟩
  · rw [a.memo (by omega) (by omega),f.memo (by omega) (by omega),
      pause,pause,if_pos rfl,if_neg (by decide),Ruler.origin]
    exact Ne.symm r
  intro i v u
  by_cases z : i= -1
  · rw [z,a.arrive.2.1,f.arrive.2.1]
  rw [a.memo (by omega) (by omega),f.memo (by omega) (by omega),pause,pause,
    if_pos rfl,if_neg (by decide),Ruler.origin]
  exact (g _ v).symm

end Rule30.HiddenTile.Yew
