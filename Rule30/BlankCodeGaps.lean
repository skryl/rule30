import Rule30.BlankCodeClock
import Rule30.BlankCodeAlign

/-!
No fixed clock or grid is needed. Start from any row with a first
high site. Each sufficiently late occurrence of a tiling by one
blank and one fixed nonblank word is separated from every other
occurrence by more than any prescribed finite gap. The alignment
may be chosen independently each time.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

theorem excludes (a : Center.Edge x b) (wide : 2≤m) (used : Used m w)
    (positive : 0<t) :
    ∃ T : Nat, ∀ u, T≤u → Tiled m w (run x u) → ¬Tiled m w (run x (u+t)) := by
  obtain ⟨d,f⟩ := used.first
  obtain ⟨j,T,_,_,s,on⟩ := switch positive a
  refine ⟨T,fun u late p q => ?_⟩
  have p' : Tiled m w (rim x u) := p.shift u
  have q' : Tiled m w (rim x (u+t)) := q.shift (u+t:Nat)
  exact blocked wide f p' q' (edge a _) (edge a _) j (s.past _ late)
    (s.changes _ late) (on u late).2 (on (u+t) (by omega)).2

/-- Visits have gaps tending to infinity, even allowing a new
grid alignment at every occurrence. -/
theorem gaps (a : Center.Edge x b) (wide : 2≤m) (used : Used m w) (L : Nat) :
    ∃ T : Nat, ∀ u v, T≤u → u<v → Tiled m w (run x u) →
      Tiled m w (run x v) → u+L<v := by
  induction L with
  | zero => exact ⟨0,fun _ _ _ e _ _ => e⟩
  | succ L ih =>
    obtain ⟨t,p⟩ := ih
    obtain ⟨r,q⟩ := excludes a wide used (Nat.succ_pos L)
    refine ⟨t+r,fun u v h e first last => ?_⟩
    have l := p u v (by omega) e first last
    have k : v≠u+(L+1) := fun same => q u (by omega) first (same ▸ last)
    omega

theorem no_schedule (a : Center.Edge x b) (wide : 2≤m) (used : Used m w)
    (f : Nat → Nat) (L : Nat) (speed : ∀k, f k<f (k+1) ∧ f (k+1)≤f k+L) :
    ¬∀k, Tiled m w (run x (f k)) := by
  intro read
  obtain ⟨T,q⟩ := gaps a wide used L
  have bound (k : Nat) : k≤f k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (speed k).1
  exact Nat.not_lt.mpr (speed T).2 (q _ _ (bound T) (speed T).1 (read T) (read _))

theorem single (f : First m w d) :
    Center.Edge (code m w (fun j => decide (j=0))) d := by
  simpa using f.edge (x:=fun j => decide (j=0)) (a:=0)
    ⟨by decide,fun i h => decide_eq_false (by omega)⟩

/-- Even the single isolated nonzero tile cannot keep producing
valid readings at any fixed positive clock, with arbitrary alignment. -/
theorem no_clock (wide : 2≤m) (used : Used m w) (positive : 0<t) (start : Nat) :
    ¬∀ k : Nat, Tiled m w (run (code m w (fun j => decide (j=0))) (start+t*k)) := by
  obtain ⟨d,f⟩ := used.first
  apply no_schedule (single f) wide used (fun k => start+t*k) t
  intro k
  rw [Nat.mul_succ];omega

/-- A different grid origin can be chosen for each input row. -/
theorem no_closure (wide : 2≤m) (used : Used m w) (positive : 0<t) :
    ¬∀ x : Row, Tiled m w x → Tiled m w (run x t) := by
  intro c
  apply no_clock wide used positive 0
  intro k
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,run]
    exact ⟨0,_,fun i => by rw [Int.sub_zero]⟩
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add]
    exact c _ ih

end Rule30.BlankCode
