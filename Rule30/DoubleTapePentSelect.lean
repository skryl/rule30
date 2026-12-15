import Rule30.DoubleTapePentLoop

/-!
A common initial header supports all five states via seven sites.
Only site −2 differs between states 0 and 4.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def change (q : State) (j : Int) :=
  decide ((q=0 ∧ j= -2) ∨ (q=1 ∧ (j=7 ∨ j=9)) ∨ (q=2 ∧ (j=18 ∨ j=19)) ∨
    (q=3 ∧ (j=27 ∨ j=31)))

def select (x : Row) (q : State) : Row := fun j => x j ^^ change q j

def patch (q : State) := [1455820195670,1455820197207,1455819147095,1446693390167,1455820195671][q.val]!

variable {x : Row} {q : State}

theorem Mode.select (h : Mode x 4) (q : State) : Mode (Pent.select x q) q := by
  have eq (q : State) (i : Fin 41) :
      ((raw 4).testBit i.val ^^ change q (-2+i.val))=(patch q).testBit i.val := by
    revert q i
    decide +kernel
  have a : Fits (Pent.select x q) (-2) 41 (patch q) := by
    intro i hi
    rw [Pent.select,h.now _ hi]
    exact eq q ⟨i,hi⟩
  have size : ∀ r : State, width r≤41 ∧ LowEq (patch r) (raw r) (width r) := by
    decide +kernel
  refine ⟨fun i hi => (a i (Nat.lt_of_lt_of_le hi (size q).1)).trans
    ((size q).2.read i hi),?_⟩
  by_cases e : q=4
  · subst q
    have same : Pent.select x 4=x := by funext j;simp [Pent.select,change]
    rw [same]
    exact h.later
  have t : ∀ r : State, r≠4 → ∀ i : Fin 5, 0<i.val → i.val≤r.val →
      lead r i.val+2≤Quick.clear (patch r) 41 (atLeg r i.val) ∧
      LowEq (evolve (patch r) (atLeg r i.val)) (value r i.val) (lead r i.val+2) :=
    by decide +kernel
  intro i p l j hi
  have v := t q e ⟨i,by omega⟩ p l
  exact (Quick.reveal a (atLeg q i) j (Nat.lt_of_lt_of_le hi v.1)).trans (v.2.read j hi)

theorem single (x : Row) (j : Int) :
    select x 0 j≠select x 4 j ↔ j= -2 := by
  simp [select,change]
  cases x j <;> simp

theorem blank (q : State) (j : Int) (l : 44≤j) : select (seed 4) q j=false := by
  rw [select,seed_blank _ _ l,change,decide_eq_false (by omega)]
  rfl

theorem initial (q : State) :
    Fits (select (seed 4) q) (-2) 82
      ([36640192284502,36640192286039,36640191235927,36631065478999,36640192284503][q.val]!) := by
  have cert : ∀ r : State, ∀ i : Fin 82,
      select (seed 4) r (-2+i.val)=
        ([36640192284502,36640192286039,36640191235927,36631065478999,36640192284503][r.val]!:Nat).testBit i.val := by
    decide +kernel
  intro i hi
  exact cert q ⟨i,hi⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
