import Rule30.CompassGrowthCounterRacePairTagNandVetoEarlier

/-!
One alarm on an eight-site aperture. Include the alternate
word at 7 through 11 with the previous three tests. Ordinary
tapes retain their exact first detections, successful vetoes
are silent, and a later change of the generated first item
again gives an exact first detection.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Guard (splice)

def ring (r : Nat → Row) (t : Nat) := seen r t ∨ alt (r t)
def hit (r : Nat → Row) (t : Nat) := ring r t ∧ ∀u<t,¬ring r u

variable {r : Nat → Row} {n t : Nat} {p : Pin}

theorem exact_of (h : exactHit r t) (g : ∀i<t,¬alt (r i)) : hit r t :=
  ⟨.inl h.1,fun i l a => a.elim (h.2 i l) (g i l)⟩

theorem plain (n : Nat) :
    hit (run (code.row (input n false false))) (tick n+2) ∧
    hit (run (code.row (input n false true))) (tick n+13) ∧
    hit (original n false) (tick n+11) ∧ ∀t,¬ring (original n true) t := by
  obtain ⟨a,b,c,d⟩ := exact_empty n
  refine ⟨exact_of a ?_,exact_of b ?_,exact_of c ?_,fun t e => e.elim (d _) ?_⟩
  · intro i l
    rw [encoded]
    by_cases u : i≤tick n
    · exact approach u
    rw [show i=tick n+1 by omega,run_add,arrives,run,run]
    exact rising (initial n false)
  · intro i l
    rw [encoded]
    by_cases u : i≤tick n
    · exact approach u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
    rw [run_add,arrives]
    exact late ((initial n true).live rfl) (by omega)
  · intro i l
    rw [original,encoded]
    exact seed_alt n false l
  by_cases u : t≤tick n
  · rw [original,encoded]
    exact approach u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
  rw [old]
  exact held_alt ((initial n true).live rfl j) (by omega)

theorem running (n : Nat) (p : Pin) (t : Nat) :
    Safe (continueAt n p t) ∧ ¬ring (continueAt n p) t := by
  have f := p.bounds
  suffices h : Safe (continueAt n p t) ∧ ¬alt (continueAt n p t) from
    ⟨h.1,fun a => a.elim (on n p t).2.2 h.2⟩
  by_cases h : t<tick n+p.time
  · rw [continueAt,splice,if_pos h,original,encoded]
    exact ⟨Nand.original n false (by omega),seed_alt n false (by omega)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [continueAt,spliced]
  have m := held_forever (l:=by omega) ((latch n p).2.2.2) j
  exact ⟨(held_safe m (by omega)).1,held_alt m (by omega)⟩

theorem after_latch (n : Nat) (p : Pin) (j : Nat) :
    let r := continueAt n p
    let u := tick n+11+11*j
    (∀i,¬ring r i) ∧ Feed (r u) ∧ Drop (r u) ∧ hit (flip r u) (u+13) := by
  let u := tick n+11+11*j
  have a : clean (continueAt n p) u := ⟨fun t _ => (running n p t).1,fun t _ => (on n p t).1⟩
  obtain ⟨c,f,g⟩ := rearm n p j
  refine ⟨fun i => (running n p i).2,f,g,exact_of (conclude a c) ?_⟩
  intro i l
  by_cases b : i<u
  · rw [flip,splice,if_pos b]
    exact fun v => (running n p i).2 (.inr v)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [flip,spliced]
  exact late c (by unfold u at *;omega)

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
