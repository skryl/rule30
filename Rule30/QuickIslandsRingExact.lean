import Rule30.QuickIslandsRingClock

/-! Every report corresponds to one marked source command,
including those arbitrarily far past a first mark. -/
namespace Rule30.Quick.Islands.Ring.Tag

theorem forward (w : Tape) (i j : Nat) (l : i<j) : clock w i<clock w j := by
  have m (k : Nat) (a : k<w.length) : whenDirect k<ready w := by
    unfold whenDirect ready resetAt;omega
  have b (k : Nat) (a : w.length≤k) (f : k<final w) :
      ready w<duringPayload w (k-w.length) ∧ duringPayload w (k-w.length)<cutoff w :=
    within _ _ (by unfold final at f;omega)
  have g : ready w≤cutoff w := by unfold cutoff;omega
  rw [clock,clock,if_neg (by omega : j≠0)]
  by_cases z : i=0
  · rw [if_pos z]
    split
    · unfold whenDirect;omega
    split
    · have := b j (by omega) (by assumption);omega
    unfold delay;omega
  rw [if_neg z]
  by_cases h : j<w.length
  · rw [if_pos h,if_pos (by omega)]
    unfold whenDirect;omega
  rw [if_neg h]
  by_cases a : i<w.length
  · rw [if_pos a]
    have := m i a
    split
    · have := b j (by omega) (by assumption);omega
    omega
  rw [if_neg a]
  by_cases y : j<final w
  · rw [if_pos y,if_pos (by omega)]
    exact grows _ _ _ (by omega)
  rw [if_neg y]
  by_cases x : i<final w
  · rw [if_pos x]
    have := b i (by omega) x
    omega
  rw [if_neg x]
  unfold delay
  by_cases q : (i-final w)/12=(j-final w)/12
  · omega
  omega

theorem same_clock {w : Tape} {i j : Nat} (e : clock w i=clock w j) : i=j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := forward w _ _ a;omega
  · exact a
  have := forward w _ _ a;omega

theorem exact (w : Tape) (t : Nat) :
    watch.fires (run (start w) t) ↔ ∃ j,target.marked (source w j) ∧ t=clock w j := by
  rw [observe]
  constructor
  · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨r,h,s,rfl⟩)
    · exact ⟨i,(classified _ _).mpr (.inl h),(direct_eq h).symm⟩
    · exact ⟨_,(classified _ _).mpr (.inr (.inl ⟨i,h,rfl⟩)),(later_eq h).symm⟩
    obtain ⟨k,m,rfl⟩ := cycles s
    exact ⟨_,(classified _ _).mpr (.inr (.inr ⟨k,h,m,rfl⟩)),(cycle_eq m).symm⟩
  rintro ⟨j,h,rfl⟩
  rcases (classified _ _).mp h with a|⟨i,g,rfl⟩|⟨k,g,m,rfl⟩
  · exact .inl ⟨j,a,direct_eq a⟩
  · exact .inr (.inl ⟨i,g,later_eq g⟩)
  exact .inr (.inr ⟨_,g,delay_signal m,cycle_eq m⟩)

theorem correct (w : Tape) :
    watch.eventually (start w) ↔ Halts CTS.next target.marked (CTS.initial machine w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,m,_⟩ := (exact _ _).mp h
    exact ⟨j,m⟩
  rintro ⟨j,m⟩
  exact ⟨_,(exact _ _).mpr ⟨j,m,rfl⟩⟩

end Rule30.Quick.Islands.Ring.Tag
