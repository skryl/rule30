import Rule30.Simulation

/-! A simulation transports to a second orbit whose alarm is
guaranteed to answer and can only answer later. Move durations
remain exactly the ones given by the first simulation. -/
namespace Rule30.Simulation
variable {C : Type} {next : C → C} {done : C → Prop} {det : Detector}

def Follows (det : Detector) (x y : Row) :=
  (det.eventually x ↔ det.eventually y) ∧
    ∀ t,det.fires (run x t) → ∃ u≤t,det.fires (run y u)

theorem Follows.quiet {x y : Row} {k : Nat} (h : Follows det x y)
    (a : ∀ j<k,¬det.fires (run y j)) : ∀ j<k,¬det.fires (run x j) := by
  intro j l g
  obtain ⟨u,e,f⟩ := h.2 j g
  exact a u (by omega) f

theorem Follows.shift {x y : Row} {k : Nat} (h : Follows det x y)
    (a : ∀ j<k,¬det.fires (run y j)) : Follows det (run x k) (run y k) := by
  have lift (z : Row) (g : ∀ j<k,¬det.fires (run z j)) :
      det.eventually (run z k) ↔ det.eventually z := by
    constructor
    · exact fun ⟨t,v⟩ => ⟨k+t,by rw [run_add];exact v⟩
    rintro ⟨t,v⟩
    have e : k≤t := Nat.le_of_not_gt (fun b => g t b v)
    exact ⟨t-k,by rw [←run_add,Nat.add_sub_of_le e];exact v⟩
  refine ⟨(lift x (h.quiet a)).trans (h.1.trans (lift y a).symm),?_⟩
  intro t g
  rw [←run_add] at g
  obtain ⟨u,e,f⟩ := h.2 _ g
  have v := Nat.le_of_not_gt (fun b => a u b f)
  exact ⟨u-k,by omega,by rw [←run_add,Nat.add_sub_of_le v];exact f⟩

def delayed (s : Simulation next done det) : Simulation next done det where
  Rel c x := ∃ y,s.Rel c y ∧ Follows det x y
  finish := by
    rintro c x ⟨y,e,f⟩ h
    exact f.1.mpr (s.finish e h)
  advance := by
    rintro c x ⟨y,e,f⟩ h
    obtain ⟨k,p,a,b⟩ := s.advance e h
    exact ⟨k,p,⟨run y k,a,f.shift b⟩,f.quiet b⟩

end Rule30.Simulation
