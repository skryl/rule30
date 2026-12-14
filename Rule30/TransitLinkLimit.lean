import Rule30.TransitLinkProgram

/-!
A limit specific to the selected scan. The launch index on the
successive clocks moves toward four, so it eventually stops changing.
Every fixed starting phase therefore gives an eventually blank data
stream in this itinerary, even as the clock periods and visited
addresses grow without bound.
-/
namespace Rule30.Transit.Link

private def distance (q : Nat) := (q-4)+(4-q)

private theorem lower (b : Bool) (q : Nat) :
    distance (route b q)≤distance q ∧
      (route b q≠q → distance (route b q)<distance q) := by
  cases b <;> simp only [distance,route,minimum] <;> split <;> omega

private theorem monotone (x : Row) (p : Nat) (r : Nat → Int) (i q n : Nat) :
    distance (visit x p r i q n)≤distance q ∧
      (visit x p r i q n≠q → distance (visit x p r i q n)<distance q) := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    have e := lower (bias x p r (i+n)) (visit x p r i q n)
    rw [visit]
    exact ⟨by omega,fun _ => by omega⟩

theorem stationary (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :
    ∃ n, ∀ u, visit x p r i q (n+u)=visit x p r i q n := by
  suffices h : ∀ d i q, distance q≤d →
      ∃ n, ∀ u, visit x p r i q (n+u)=visit x p r i q n from h _ i q (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro i q h
    refine ⟨0,fun u => ?_⟩
    have a := (monotone x p r i q u).2
    rw [Nat.zero_add,show visit x p r i q 0=q by rfl]
    omega
  | succ d ih =>
    intro i q h
    by_cases c : ∀ u, visit x p r i q u=q
    · exact ⟨0,fun u => (c _).trans (c _).symm⟩
    obtain ⟨k,e⟩ := Classical.not_forall.mp c
    have a := (monotone x p r i q k).2 e
    obtain ⟨n,w⟩ := ih (i+k) (visit x p r i q k) (by omega)
    refine ⟨k+n,fun u => ?_⟩
    rw [Nat.add_assoc,visit.add,visit.add _ _ _ _ _ k n,w]

theorem Level.eventually_blank {x : Row} {p i : Nat} {r : Nat → Int}
    (h : Level x p r i) (q : Nat) :
    ∃ n, ∀ u, datum x p r i q (n+u)=false := by
  obtain ⟨n,w⟩ := stationary x p r i q
  refine ⟨n,fun u => ?_⟩
  have eq (j : Nat) :
      control x p r i q (n+j)=decide (visit x p r i q n%2=1) := by
    rw [control,state,memory.zero,(h.more _).phase,w]
  have v := h.scan q (n+u)
  rw [Nat.add_assoc,eq,eq] at v
  exact (show ∀ a b : Bool, a=(a ^^ b) → b=false by decide) _ _ v

end Rule30.Transit.Link
