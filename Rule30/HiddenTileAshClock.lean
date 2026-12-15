import Rule30.HiddenTileAshVeto

/-! The same site and the same delay work at every renewal.
Compare all consecutive periods, with no supplied phase or
table of expected samples. -/
namespace Rule30.HiddenTile.Ash

def changed (r : Nat → Row) (t : Nat) := r (period+t) station≠r t station
def broken (r : Nat → Row) := ∃ t,changed r t
def next (r : Nat → Row) := fun t => r (period+t)

variable {x y : Row} {p b s : Bool} {r v : Nat → Row} {t : Nat}

theorem Course.next (g : Course p r b) : Course p (Ash.next r) (p && b) := by
  have e : Ash.next r=run (r period) := funext g.later
  rw [e,←g.advance.2]
  exact g.advance.1.course

theorem Course.value (g : Course p r b) (h : gap t) : r t station=(!b) := by
  have z := g.compare g (t:=t) (by unfold gap at h;unfold period;omega)
  rwa [if_pos h] at z

theorem Course.diff (g : Course p r b) (h : Course p v s) (l : t<period) :
    r t station≠v t station ↔ gap t ∧ b≠s := by
  by_cases u : gap t
  · rw [g.value u,h.value u]
    cases b <;> cases s <;> simp [u]
  rw [g.compare h l,if_neg u]
  simp [u]

theorem Course.equal (g : Course p r b) (h : Course p v b) (t : Nat) :
    r t station=v t station := by
  induction t using Nat.strongRecOn generalizing r v b with
  | ind t ih =>
    by_cases l : t<period
    · rw [g.compare h l]
      split
      · exact (h.value (by assumption)).symm
      rfl
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    exact ih u (by unfold period;omega) g.next h.next

theorem Course.exact (g : Course p r b) (t : Nat) :
    changed r t ↔ gap t ∧ b=true ∧ p=false := by
  by_cases l : t<period
  · change Ash.next r t station≠r t station ↔ _
    rw [g.next.diff g l]
    cases p <;> cases b <;> simp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have h : Course p (Ash.next (Ash.next r)) (p && b) := by
    have v := g.next.next
    rwa [show (p && (p && b))=(p && b) by cases p <;> rfl] at v
  have v := h.equal g.next u
  have q : ¬gap (period+u) := by unfold gap period;omega
  change Ash.next (Ash.next r) u station≠Ash.next r u station ↔ _
  rw [v]
  simp [q]

theorem Course.broken (g : Course p r b) : Ash.broken r ↔ b=true ∧ p=false := by
  constructor
  · rintro ⟨t,h⟩
    exact ((g.exact t).mp h).2
  exact fun z => ⟨13004,(g.exact _).mpr ⟨by decide,z⟩⟩

theorem Ready.occupied (g : Ready p x) :
    Cedar.occupied (tape x) ↔ x 0=true :=
  (Cedar.transcript g.window 0).2.2.2.2.2

theorem Ready.future (g : Ready p x) (k : Nat) :
    run x (period*(k+1)) 0=(p && x 0) := by
  induction k with
  | zero => exact g.advance.2
  | succ k ih =>
    rw [Nat.mul_succ,run_add,(g.again _).advance.2,ih]
    cases p <;> rfl

theorem Ready.raw (g : Ready p x) (k : Nat) :
    Spruce.Window (tape (run x (period*(k+1)))) (p && x 0) := by
  have h := (g.again (k+1)).window
  rwa [g.future k] at h

def marked (x : Row) := ∃ k, Cedar.occupied (tape (run x (period*k)))

theorem Ready.report (g : Ready false x) :
    broken (run x) ↔ marked x := by
  rw [g.course.broken]
  constructor
  · intro e
    exact ⟨0,g.occupied.mpr e.1⟩
  rintro ⟨k,h⟩
  cases k with
  | zero => exact ⟨g.occupied.mp h,rfl⟩
  | succ k =>
    have v := (g.again (k+1)).occupied.mp h
    rw [g.future k] at v
    contradiction

theorem Ready.veto (g : Ready p x) (h : x 0=true) :
    (∀t,Ash.writer x t station=Ash.child x t station) ∧
    ¬broken (Ash.writer x) ∧ ¬broken (Ash.child x) ∧
    ∀t,Ash.writer x t station=run (start p false) t station := by
  have a := g.writer h
  have b := g.child h
  have e := (initialized p false).1.course
  rw [(initialized p false).2] at e
  exact ⟨a.equal b,by rw [a.broken];simp,by rw [b.broken];simp,a.equal e⟩

theorem signal (s : Bool) (t : Nat) :
    changed (run (start false s)) t ↔ gap t ∧ s=true := by
  rw [(initialized false s).1.course.exact,(initialized false s).2]
  simp

end Rule30.HiddenTile.Ash
