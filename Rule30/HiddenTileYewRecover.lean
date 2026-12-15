import Rule30.HiddenTileYewPhase

/-! After a card has used its selector, all lower data are retained
in a triangular order. The selector itself can be changed between
two installations without affecting that order. -/
namespace Rule30.HiddenTile.Yew
open Routing.Op (Pins)
open Difference.Pivot.Port (Card paint)
open Fir (view)

def Edge (x y : Row) (j : Int) := j<0 ∧ x j≠y j ∧ ∀i,j<i → i<0 → x i=y i

variable {x y r z p : Row} {c : Card} {j : Int} {w : Nat}

theorem panel.pins (c : Card) (h : Pins r w p) :
    Pins (panel c r) (21660+w) (panel c p) := by
  intro i l _
  rw [panel,panel,paint,paint]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro u a _
    apply Cedar.prepSame
    intro v b d
    exact h (8688+v) (by omega) (by omega)
  rfl

theorem panel.zero (c : Card) (r p : Row) : Pins (panel c r) 21660 (panel c p) :=
  panel.pins c (w:=0) (fun _ _ _ => by omega)

theorem panel.top (c : Card) (r : Row) : panel c r (-1)=false := by
  rw [panel,paint,if_neg (by omega)]
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> decide

def graft (x y : Row) : Row := fun i => if i<0 then y i else x i

theorem distance (h : Rightmost x y j) :
    Rightmost (outlet x) (outlet y) (j+21660) := by
  have g := h.after 12965
  refine ⟨?_,?_⟩
  · rw [outlet,outlet,view,view,show -8695+(j+21660)=j+↑(12965:Nat) by omega]
    exact g.1
  intro i l
  rw [outlet,outlet,view,view]
  exact g.2 (-8695+i) (by omega)

theorem recover (g : Pins x 21660 (panel c r)) :
    Entry x (x 0) c (outlet x) := by
  let z := graft x (panel c (outlet x))
  have a : Entry z (x 0) c (outlet x) := ⟨rfl,fun i l => if_pos l⟩
  have h : ∀i≥ -21660,x i=z i := by
    intro i l
    unfold z graft
    split
    · rename_i q
      exact (g _ (by omega) q).trans (panel.zero _ _ _ _ (by omega) q)
    rfl
  have e : x=z := by
    apply Classical.byContradiction
    intro p
    obtain ⟨j,d⟩ := exists_rightmost p (r:= -21660) (fun _ f => h _ (by omega))
    have v : j< -21660 := Classical.byContradiction (fun f => d.1 (h _ (by omega)))
    exact (distance d).1 (a.emits.1 _ (by omega)).symm
  exact ⟨rfl,fun i l => (congrFun e i).trans (a.2 _ l)⟩

theorem Edge.release (d : Edge x y j) (q : j< -21660)
    (g : Pins y 21660 (panel c r)) : Edge (outlet x) (outlet y) (j+21660) := by
  let z := graft x y
  have a : Entry z (x 0) c (outlet y) := by
    refine ⟨rfl,?_⟩
    intro i l
    rw [show z i=y i by exact if_pos l]
    exact (recover g).2 _ l
  have h : Rightmost x z j := by
    unfold z graft
    refine ⟨by dsimp only;rw [if_pos d.1];exact d.2.1,?_⟩
    intro i l
    dsimp only
    split
    · exact d.2.2 _ l (by assumption)
    rfl
  have f := distance h
  refine ⟨by omega,?_,?_⟩
  · rw [←a.emits.1 _ (by omega)]
    exact f.1
  intro i l u
  exact (f.2 _ l).trans (a.emits.1 _ u)

end Rule30.HiddenTile.Yew
