import Rule30.QuickIslandsRingDirect

/-! Every physical alarm is either a direct mark, a first
generation mark, or one of the indefinitely repeated marks. -/
namespace Rule30.Quick.Islands.Ring.Tag

def whenLater (w : Tape) (i : Nat) := ready w+720*i+317
def cutoff (w : Tape) := ready w+720*w.length

theorem loaded_data (w : Tape) :
    armed (body w) (parity w 0) (run (start w) (ready w)) := by
  rw [ready,run_add]
  exact (calibrated (occupancy_start w)).2

theorem early (w : Tape) (t : Nat) (l : t<ready w) :
    watch.fires (run (start w) t) ↔ ∃ i,Direct w i ∧ t=whenDirect i := by
  constructor
  · intro h
    have a : 240≤t := by
      apply Classical.byContradiction;intro g
      exact (opener w).1 t (by omega) h
    have b : t<resetAt w := by
      apply Classical.byContradiction;intro g
      have z := (calibrated (occupancy_start w)).1 (t-resetAt w) (by unfold ready at l;omega)
      rw [←run_add,Nat.add_sub_of_le (by omega)] at z
      exact z h
    have e := direct_events (opener w).2 (t-240) (by unfold resetAt at b;omega)
    rw [←run_add,Nat.add_sub_of_le a] at e
    obtain ⟨i,m,n,p,q⟩ := e.mp h
    exact ⟨i,⟨m,by simpa using n,p⟩,by unfold whenDirect;omega⟩
  rintro ⟨i,⟨m,n,p⟩,rfl⟩
  rw [show whenDirect i=240+(240*i+77) by unfold whenDirect;omega,run_add]
  exact (direct_events (opener w).2 _ (by omega)).mpr ⟨i,m,by simpa using n,p,rfl⟩

theorem observe (w : Tape) (t : Nat) :
    watch.fires (run (start w) t) ↔
      (∃ i,Direct w i ∧ t=whenDirect i) ∨
      (∃ i,Later w i ∧ t=whenLater w i) ∨
      (∃ r,Steady w ∧ signal r ∧ t=cutoff w+r) := by
  constructor
  · intro h
    by_cases a : t<ready w
    · exact .inl ((early _ _ a).mp h)
    have q := events (loaded_data w) (t-ready w)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at q
    rcases q.mp h with ⟨i,e,f⟩|⟨r,e,f,g⟩
    · exact .inr (.inl ⟨i,e,by unfold whenLater;omega⟩)
    exact .inr (.inr ⟨r,e,f,by unfold cutoff;omega⟩)
  rintro (⟨i,m,rfl⟩|⟨i,m,rfl⟩|⟨r,m,s,rfl⟩)
  · apply (early _ _ (by unfold whenDirect ready resetAt;have := m.1;omega)).mpr
    exact ⟨i,m,rfl⟩
  · rw [whenLater,Nat.add_assoc,run_add]
    exact (events (loaded_data w) _).mpr (.inl ⟨i,m,rfl⟩)
  rw [cutoff,Nat.add_assoc,run_add]
  exact (events (loaded_data w) _).mpr (.inr ⟨r,m,s,rfl⟩)

theorem steady_state (w : Tape) :
    State terminal (parity w w.length) (run (start w) (cutoff w)) := by
  rw [cutoff,run_add]
  exact terminal_state (loaded_data _)

theorem recurring (w : Tape) (r : Nat) :
    watch.fires (run (start w) (cutoff w+r)) ↔ Steady w ∧ signal r := by
  rw [run_add,blink (steady_state _),finish]

theorem unlimited (w : Tape) :
    (∀ n,∃ t≥n,watch.fires (run (start w) t)) ↔ Steady w := by
  constructor
  · intro h
    obtain ⟨t,a,b⟩ := h (cutoff w)
    have g := recurring w (t-cutoff w)
    rw [Nat.add_sub_of_le a] at g
    exact (g.mp b).1
  intro h n
  exact ⟨cutoff w+(26+17*n),by omega,(recurring _ _).mpr ⟨h,by unfold signal;omega⟩⟩

end Rule30.Quick.Islands.Ring.Tag
