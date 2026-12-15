import Rule30.QuickIslandsResult

/-! An external comparison clock for all source command rows.
It uses the cumulative source output lengths. Neither installation
nor detection requires this clock. -/
namespace Rule30.Quick.Islands.Tag

/-- Last command boundary up to n at which at most r bits
have been written. Several consecutive empty writes can tie. -/
def boundary (w : Tape) (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if total w (n+1)≤r then n+1 else boundary w r n

theorem bounds (w : Tape) (r n : Nat) :
    boundary w r n≤n ∧ total w (boundary w r n)≤r ∧
      ∀ i≤n,total w i≤r → i≤boundary w r n := by
  induction n with
  | zero =>
    change 0≤0 ∧ 0≤r ∧ ∀ i≤0,total w i≤r → i≤0
    exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ h _ => h⟩
  | succ n ih =>
    rw [boundary]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun _ h _ => h⟩
    refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
    intro i h e
    have a : i≠n+1 := by rintro rfl;contradiction
    exact ih.2.2 _ (by omega) e

def origin (w : Tape) (r : Nat) := boundary w r w.length

theorem previous (w : Tape) (r : Nat) : total w (origin w r)≤r := (bounds w r _).2.1

theorem ordered (w : Tape) (r s : Nat) (h : r≤s) : origin w r≤origin w s :=
  (bounds w s _).2.2 _ (bounds _ _ _).1 (Nat.le_trans (previous w _) h)

theorem exact_origin {w : Tape} {i : Nat} (h : Later w i) :
    origin w (total w i)=i := by
  have a := bounds w (total w i) w.length
  have b := a.2.2 _ (Nat.le_of_lt h.1) (Nat.le_refl _)
  by_cases l : origin w (total w i)≤i
  · exact Nat.le_antisymm l b
  have e := (growth w (i+1) (origin w (total w i)) (by omega)).1
  have := previous w (total w i)
  have := h.data.2.2
  omega

def Layout.extra (d : Layout) (w : Tape) (r : Nat) :=
  d.when (secondSlot w (origin w r))+(r-total w (origin w r))

def Layout.clock (d : Layout) (w : Tape) (j : Nat) :=
  if j=0 then 0 else if j<w.length then d.when (firstSlot j) else d.extra w (j-w.length)

theorem Layout.goes (d : Layout) (w : Tape) (r s : Nat) (h : r<s) :
    d.extra w r<d.extra w s := by
  have a := ordered w r s (Nat.le_of_lt h)
  have b := growth w _ _ a
  have c := d.spacing (secondSlot w (origin w r)) (secondSlot w (origin w s))
    (by unfold secondSlot;omega)
  have l := previous w r
  have u := previous w s
  unfold Layout.extra
  unfold secondSlot at c ⊢
  omega

theorem Layout.forward (d : Layout) (w : Tape) (i j : Nat) (h : i<j) :
    d.clock w i<d.clock w j := by
  rw [Layout.clock,Layout.clock,if_neg (by omega : j≠0)]
  by_cases e : i=0
  · rw [if_pos e]
    split
    · exact d.positive _
    unfold Layout.extra
    exact Nat.lt_of_lt_of_le (d.positive _) (Nat.le_add_right _ _)
  rw [if_neg e]
  by_cases l : j<w.length
  · rw [if_pos l,if_pos (by omega : i<w.length)]
    have := d.spacing (firstSlot i) (firstSlot j) (by unfold firstSlot;omega)
    unfold firstSlot at *
    omega
  rw [if_neg l]
  by_cases a : i<w.length
  · rw [if_pos a,Layout.extra]
    have := d.spacing (firstSlot i) (secondSlot w (origin w (j-w.length)))
      (by unfold firstSlot secondSlot;omega)
    unfold firstSlot secondSlot at *
    omega
  rw [if_neg a]
  exact d.goes w _ _ (by omega)

theorem Layout.same (d : Layout) (w : Tape) (i j : Nat)
    (e : d.clock w i=d.clock w j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := d.forward w _ _ l;omega
  · exact l
  have := d.forward w _ _ l;omega

theorem Layout.direct {w : Tape} {i : Nat} (d : Layout) (h : Direct w i) :
    d.clock w i=d.when (firstSlot i) := by
  rw [Layout.clock,if_neg (by have := h.2.1;omega),if_pos h.1]

theorem Layout.later {w : Tape} {i : Nat} (d : Layout) (h : Later w i) :
    d.clock w (w.length+total w i)=d.when (secondSlot w i) := by
  have := h.1
  rw [Layout.clock,if_neg (by omega),if_neg (by omega),Layout.extra,
    show w.length+total w i-w.length=total w i by omega,exact_origin h,
    Nat.sub_self,Nat.add_zero]

theorem Layout.exact (d : Layout) (w : Tape) (t : Nat) :
    watch.fires (run (d.install w) t) ↔
      ∃ j,target.marked (config w j) ∧ t=d.clock w j := by
  rw [d.scans]
  constructor
  · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
    · exact ⟨i,(marked _ _).mpr (.inl h),(d.direct h).symm⟩
    exact ⟨_,(marked _ _).mpr (.inr ⟨i,h,rfl⟩),(d.later h).symm⟩
  rintro ⟨j,m,rfl⟩
  rcases (marked _ _).mp m with h|⟨i,h,rfl⟩
  · exact .inl ⟨j,h,d.direct h⟩
  exact .inr ⟨i,h,d.later h⟩

end Rule30.Quick.Islands.Tag
