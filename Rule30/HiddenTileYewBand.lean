import Rule30.HiddenTileYewGate

/-! Read just a bounded western portion of a card. The portion
includes the receiver and all the data it must restore. -/
namespace Rule30.HiddenTile.Yew
open Fir (view)
open Difference.Pivot.Port (Card)
open Ruler (frame)
open Oak (front window Strike)

def width (n w : Nat) := 22999+423*n+w
def Loaded (x : Row) (s : Bool) (c : Card) (n w : Nat) (y : Row) :=
  x 0=s ∧ ∀i,-↑(width n w)≤i → i<0 → x i=panel c (fixed n y) i
def cancel (x : Row) (d j : Nat) :=
  view (Reed.history (Ash.arrive (front x)) d j 4323) 1

variable {x y z : Row} {s : Bool} {c : Card} {n w d j : Nat}

theorem Loaded.more (g : Loaded x s c n w y) :
    ∃z, Entry z s c (fixed n y) ∧ ∀i≥ -↑(width n w),x i=z i := by
  let z : Row := fun i => if i<0 then panel c (fixed n y) i else x i
  refine ⟨z,⟨g.1,fun _ h => if_pos h⟩,?_⟩
  intro i l
  unfold z
  split
  · exact g.2 _ l (by assumption)
  rfl

theorem Loaded.window (g : Loaded x s c n w y) : Spruce.Window (Oak.window x) (c.use s) := by
  obtain ⟨z,h,a⟩ := g.more
  have v := h.ready.window
  intro i l
  rw [←v _ l,Oak.window,Ash.tape,Elm.arrive,Elm.arrive,view,view,view,view]
  apply light_cone
  intro k p _
  exact a _ (by unfold width;omega)

theorem Loaded.fires (g : Loaded x s c n w y) :
    Cedar.occupied (Oak.window x) ↔ c.use s=true := (Cedar.transcript g.window 0).2.2.2.2.2

theorem Loaded.sends (g : Loaded x s c n w y) : Armed (outlet x) (c.use s) n w y := by
  obtain ⟨z,h,a⟩ := g.more
  have e (i : Int) (l : ray n-↑w≤i) : outlet x i=outlet z i := by
    rw [outlet,outlet,view,view]
    apply light_cone
    intro k p _
    exact a _ (by unfold width;unfold ray at l;omega)
  refine ⟨fun i l p => (e i l).trans (h.emits.1 _ p),?_⟩
  intro i l
  rw [e _ (by unfold ray;omega)]
  exact h.emits.2 _ l

theorem Loaded.canceled (g : Loaded x s c n w y) (l : c.use s=true) (h : Strike d j) :
    Armed (cancel x d j) false n w y := by
  obtain ⟨z,q,a⟩ := g.more
  have e (i : Int) (l : ray n-↑w≤i) : cancel x d j i=cancel z d j i := by
    rw [cancel,cancel,view,view]
    apply Birch.editCone
    intro k p _
    rw [Elm.arrive,Elm.arrive,view,view]
    apply light_cone
    intro u v _
    exact a _ (by unfold width;unfold ray at l;omega)
  refine ⟨fun i l' p => (e i l').trans ((q.canceled l h).1 _ p),?_⟩
  intro i l'
  rw [e _ (by unfold ray;omega)]
  exact (q.canceled l h).2 _ l'

end Rule30.HiddenTile.Yew
