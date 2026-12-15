import Rule30.DoubleTapeQuadLoop

/-!
A common initial header supports all four states via five sites.
Only site −2 differs between states 0 and 3.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def change (q : State) (j : Int) :=
  decide ((q=0 ∧ j= -2) ∨ (q=1 ∧ (j=7 ∨ j=9)) ∨ (q=2 ∧ (j=18 ∨ j=19)))

def select (x : Row) (q : State) : Row := fun j => x j ^^ change q j

def patch (q : State) := [1436895062,1436896599,1435846487,1436895063][q.val]!

variable {x : Row} {q : State}

theorem Mode.select (h : Mode x 3) (q : State) : Mode (Quad.select x q) q := by
  have eq (q : State) (i : Fin 31) :
      ((raw 3).testBit i.val ^^ change q (-2+i.val))=(patch q).testBit i.val := by
    revert q i
    decide +kernel
  have a : Fits (Quad.select x q) (-2) 31 (patch q) := by
    intro i hi
    rw [Quad.select,h.now _ hi]
    exact eq q ⟨i,hi⟩
  have size : ∀ r : State, width r≤31 ∧ LowEq (patch r) (raw r) (width r) := by
    decide +kernel
  refine ⟨fun i hi => (a i (Nat.lt_of_lt_of_le hi (size q).1)).trans
    ((size q).2.read i hi),?_⟩
  by_cases e : q=3
  · subst q
    have same : Quad.select x 3=x := by funext j;simp [Quad.select,change]
    rw [same]
    exact h.later
  have t : ∀ r : State, r≠3 →
      span r≤Quick.clear (patch r) 31 (age r) ∧
      LowEq (evolve (patch r) (age r)) (held r) (span r) := by decide +kernel
  intro i hi
  exact (Quick.reveal a (age q) i (Nat.lt_of_lt_of_le hi (t q e).1)).trans ((t q e).2.read i hi)

theorem single (x : Row) (j : Int) :
    select x 0 j≠select x 3 j ↔ j= -2 := by
  simp [select,change]
  cases x j <;> simp

theorem blank (q : State) (j : Int) (l : 33≤j) : select (seed 3) q j=false := by
  rw [select,seed_blank _ _ l,change,decide_eq_false (by omega)]
  rfl

theorem initial (q : State) :
    Fits (select (seed 3) q) (-2) 62
      ([33649149782,33649151319,33648101207,33649149783][q.val]!) := by
  have cert : ∀ r : State, ∀ i : Fin 62,
      select (seed 3) r (-2+i.val)=
        ([33649149782,33649151319,33648101207,33649149783][r.val]!:Nat).testBit i.val := by
    decide +kernel
  intro i hi
  exact cert q ⟨i,hi⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
