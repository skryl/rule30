import Rule30.TwoColumnRegion

/-! Locally sufficient conditions for handing quantitative bounds
to the next group of instructions. A closed running group has no
finite exit and needs no internal analysis. -/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}

def closed (p : Table m) := ∀ s, ¬stopped p s → ¬stopped p (step p s)

def simple (p : Table m) :=
  closed p ∨ Transfer.pair p ∨ Blind.terminal p ∨ Blind.terminal (swapped p) ∨
    Blind.blind p ∨ Blind.blind (swapped p)

def capacity (m b : Nat) := max (b+Height.stages m b)
  (max (Height.width m (2*b+25)) (reserve m b))

structure Exit (p : Table m) (s : State m) (b h : Nat) : Prop where
  time : h<Transfer.cutoff m b
  size : covers (stateAt p s h) (capacity m b)

theorem Exit.reverse (e : Exit (swapped p) (exchange s) b h) : Exit p s b h := by
  have t := e.size
  rw [Route.swapped_run] at t
  exact ⟨e.time,mirror t⟩

theorem small (v : covers s b) (l : h<Height.stages m b) : Exit p s b h := by
  refine ⟨by unfold Transfer.cutoff Blind.deadline;omega,?_⟩
  exact raise (step_size p s v h) (by unfold capacity;omega)

theorem ends (a : First.atStep p s h) (v : covers s b) (u : Blind.terminal p) :
    Exit p s b h :=
  small v (Height.early (Or.inl (Height.monotone p)) v (Blind.erase u a))

theorem elapsed (a : First.atStep p s h) (v : covers s b) (u : Blind.blind p) :
    Exit p s b h := by
  have := Blind.clock u v a
  exact ⟨by unfold Transfer.cutoff Blind.deadline;omega,
    raise (blind a v u) (by unfold capacity;omega)⟩

theorem sealed (a : First.atStep p s h) (u : closed p) : h=0 := by
  cases h with
  | zero => rfl
  | succ h =>
    have e : stopped p (stateAt p s (h+1)) := a.1
    rw [Height.last] at e
    exact False.elim (u (stateAt p s h) (a.2 h (by omega)) e)

theorem estimate (a : First.atStep p s h) (v : covers s b) (u : simple p) :
    Exit p s b h := by
  rcases u with z|z|z|z|z|z
  · rw [sealed a z]
    exact small v (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by have := v.1;omega)))
  · have l := Transfer.limit a v z
    have w := paired a v z
    have f := Height.box a (raise v (by omega)) w (Nat.le_refl _)
    exact ⟨by unfold Transfer.cutoff;omega,raise f (by unfold capacity;omega)⟩
  · exact ends a v z
  · exact (ends (Height.mirror a) (mirror v) z).reverse
  · exact elapsed a v z
  exact (elapsed (Height.mirror a) (mirror v) z).reverse

end Rule30.Two.Column.Path.Region
