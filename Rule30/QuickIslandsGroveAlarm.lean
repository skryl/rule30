import Rule30.QuickIslandsGroveCode

/-! Each payload bit at which the queue could report has a fixed
slot, independent of both earlier letters and later letters. -/
namespace Rule30.Quick.Islands.Grove

def trial (d : Nat) (w : Data) (i : Nat) := Tag.secondSlot (coded d w) (4*i+1)

def fire (D : Layout) (d : Nat) (w : Data) (i : Nat) := D.when (trial d w i)

theorem scheduled (D : Layout) (d : Nat) {w v : Data} (e : w.length=v.length) (i : Nat) :
    fire D d w i=fire D d v i := by
  simp only [fire,trial,Tag.secondSlot,size,e]

theorem step (D : Layout) (d : Nat) (w : Data) (i j : Nat) (l : i≤j) :
    fire D d w i + 16*(j-i) ≤ fire D d w j := by
  have a := D.spacing (trial d w i) (trial d w j) (by unfold trial Tag.secondSlot;omega)
  unfold fire trial Tag.secondSlot at *
  omega

theorem margin (D : Layout) (d : Nat) (w : Data) (i : Nat) :
    ready d w.length+9<fire D d w i := by
  have b : ∀ n : Nat,n≤slot n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have := greater n
      omega
  have l : ready d w.length+9<240*trial d w i+77 := by
    rw [trial,Tag.secondSlot,size,pad]
    omega
  unfold fire
  cases D
  · exact l
  have := b (trial d w i)
  simp only [Tag.Layout.when,date]
  omega

theorem observe (D : Layout) (d : Nat) (w : Data) (t : Nat) :
    watch.fires (run (D.install (coded d w)) t) ↔ ∃ i,hit w i ∧ t=fire D d w i := by
  rw [D.scans]
  constructor
  · rintro (⟨j,h,_⟩|⟨j,h,e⟩)
    · exact False.elim (no_direct _ _ h)
    obtain ⟨i,q,rfl⟩ := (lifted _ _).mp h
    exact ⟨i,(placed _ _ _).mp q,e⟩
  rintro ⟨i,h,rfl⟩
  exact Or.inr ⟨_,(lifted _ _).mpr ⟨i,(placed _ _ _).mpr h,rfl⟩,rfl⟩

theorem exact_trial (D : Layout) (d : Nat) (w : Data) (i : Nat) :
    watch.fires (run (D.install (coded d w)) (fire D d w i)) ↔ hit w i := by
  rw [observe]
  constructor
  · rintro ⟨j,h,e⟩
    have c : i=j := by
      rcases Nat.le_total i j with a|a
      · have := step D d w i j a;omega
      have := step D d w j i a;omega
    rwa [c]
  exact fun h => ⟨i,h,rfl⟩

theorem eventual (D : Layout) (d : Nat) (w : Data) :
    watch.eventually (D.install (coded d w)) ↔
      Halts CTS.next target.marked (CTS.initial machine (input d w)) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,q,e⟩ := (observe _ _ _ _).mp h
    exact ⟨_,(classified _ _ _).mpr ⟨i,q,rfl⟩⟩
  rintro ⟨j,h⟩
  obtain ⟨i,q,e⟩ := (classified _ _ _).mp h
  exact ⟨_,(exact_trial _ _ _ _).mpr q⟩

end Rule30.Quick.Islands.Grove
