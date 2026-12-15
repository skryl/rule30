import Rule30.QuickIslandsScan

/-! Every report has a unique input opportunity. Direct and
generated marks are observed on every finite tape of this
specific cyclic tag program, including after a first report. -/
namespace Rule30.Quick.Islands.Tag

inductive Layout where
  | compact
  | apart
  deriving DecidableEq

def Layout.install (d : Layout) (w : Tape) := match d with
  | .compact => row (load w) (seed false)
  | .apart => board (load w)

def Layout.when (d : Layout) (i : Nat) := match d with
  | .compact => 240*i+77
  | .apart => date i

theorem Layout.spacing (d : Layout) (i j : Nat) (l : i≤j) :
    d.when i+4*(j-i)≤d.when j := by
  cases d
  · simp only [Layout.when];omega
  exact grows_date _ _ l

theorem Layout.positive (d : Layout) (i : Nat) : 0<d.when i := by
  cases d <;> simp only [Layout.when,date] <;> omega

theorem Layout.scans (d : Layout) (w : Tape) (t : Nat) :
    watch.fires (run (d.install w) t) ↔
      (∃ i,Direct w i ∧ t=d.when (firstSlot i)) ∨
      (∃ i,Later w i ∧ t=d.when (secondSlot w i)) := by
  have a : watch.fires (run (d.install w) t) ↔
      ∃ j,(load w j).report (reg (load w) false j)=true ∧ t=d.when j := by
    cases d
    · exact report _ _ _
    exact continuous _ _
  rw [a]
  constructor
  · rintro ⟨j,b,rfl⟩
    rcases (event _ _).mp b with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
    · exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨i,h,rfl⟩
  rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact ⟨_,(direct h.1).mpr h,rfl⟩
  exact ⟨_,(later h.1).mpr h,rfl⟩

theorem Layout.correct (d : Layout) (w : Tape) :
    watch.eventually (d.install w) ↔ Halts CTS.next target.marked (CTS.initial machine w) := by
  constructor
  · rintro ⟨t,g⟩
    rcases (d.scans w t).mp g with ⟨i,h,_⟩|⟨i,h,_⟩
    · exact ⟨i,(marked _ _).mpr (.inl h)⟩
    exact ⟨_,(marked _ _).mpr (.inr ⟨i,h,rfl⟩)⟩
  rintro ⟨j,g⟩
  rcases (marked w j).mp g with h|⟨i,h,_⟩
  · exact ⟨_,(d.scans w _).mpr (.inl ⟨j,h,rfl⟩)⟩
  exact ⟨_,(d.scans w _).mpr (.inr ⟨i,h,rfl⟩)⟩

theorem Layout.empty (d : Layout) : ¬watch.eventually (d.install []) := by
  rintro ⟨t,g⟩
  simpa [Direct,Later] using (d.scans _ _).mp g

end Rule30.Quick.Islands.Tag
