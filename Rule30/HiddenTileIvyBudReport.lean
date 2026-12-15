import Rule30.HiddenTileIvyBudQueue

/-! A fixed one-site word recognizes exhaustion. A second
word recognizes productive generated launches. Both tests
scan every ordinary tick, with no required alignment. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)

def activeWord (r : Nat → Row) (n t : Nat) :=
  ∀u,u<length n+length n → r (t+u) 0=run (seed n 3) u 0

variable {x : Row} {i : Slot} {t k n : Nat} {r : Nat → Row}

theorem activeWord.excludes (h : activeWord r n t) :
    ¬matchParity r n (t+length n) := by
  have a : count r n (t+length n)=count (run (seed n 3)) n (length n) := by
    apply parity.equal
    intro j l
    rw [Nat.add_assoc,h _ (by omega)]
  rw [matchParity,a]
  exact Ready.ones (seed.ready n 3) _

theorem Ready.active (g : Ready x n (recovered true)) (k : Nat) :
    activeWord (run x) n (length n*k) := by
  have a : Ready (seed n 3) n (recovered true) := seed.ready _ _
  intro u _
  have z := g.compare a (k+u/length n) (u/length n) (Nat.mod_lt u (length.pos n))
  rw [state.constant,state.constant,Nat.mul_add,Nat.add_assoc,Nat.div_add_mod] at z
  exact Decidable.byContradiction (fun h => (by simp [differs] :
    ¬differs (recovered true) (recovered true) (u%length n)) (z.mp h))

theorem Ready.after (g : Ready x n i) (h : product i=false) (l : length n≤t) :
    matchParity (run x) n t := by
  rw [g.parityAt]
  unfold responds odd
  unfold length at l
  rcases cases4 i with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl,by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl,Or.inr (by omega)⟩)
  contradiction

theorem Ready.positive (g : Ready x n i) :
    (∃t,activeWord (run x) n t) ↔ product i=true := by
  constructor
  · rintro ⟨t,h⟩
    cases z : product i
    · exact False.elim (h.excludes (g.after z (by omega)))
    rfl
  intro h
  have z : i=recovered true := (by decide : ∀j : Slot,product j=true → j=recovered true) i h
  rw [z] at g
  exact ⟨_,g.active 0⟩

namespace Block

variable {a b : Bool}

theorem Loaded.classify (g : Loaded x n a b) :
    ((∃t,alarm (run x) (4*n) t) ↔ Halts CTS.next CTS.halted (CTS.initial source (word n a b))) ∧
    ((∃t,matchParity (run x) (4*n) t) ↔ Halts CTS.next CTS.halted (CTS.initial source (word n a b))) ∧
    ((∃t,activeWord (run x) (4*n) t) ↔ Halts CTS.next target.marked (CTS.initial source (word n a b))) := by
  rw [(Ready.exact g).1,(Ready.exact g).2,Ready.positive g,halts,targetEvent,
    product,Willow.pair.left,Willow.pair.right]
  simp

theorem Loaded.allMarks (g : Loaded x n a b) (k : Nat) :
    activeWord (run x) (4*n) (length (4*n)*k) ↔ Block.marked n a b (4*n+(4*k+3)) := by
  rw [marks,and_iff_left (And.intro (by omega) (by omega))]
  constructor
  · intro e
    have z := (Ready.positive g).mp ⟨_,e⟩
    rwa [product,Willow.pair.left,Willow.pair.right] at z
  intro h
  cases a <;> cases b <;> first | contradiction | exact Ready.active g k

end Block
end Rule30.HiddenTile.Ivy.Bud
