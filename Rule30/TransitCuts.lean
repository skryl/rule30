import Rule30.TransitExtension

/-!
Invariant labels may be discontinuous on a boundary. We keep them on
dense open domains where each value has a finite prefix witness.
A point splits if some label distinguishes its two one-bit extensions.
-/
namespace Rule30.Transit.Cuts

/-- Keep points where the two possible extra bits are both allowed. -/
def pair (D : Domain) : Domain := fun x => D (cons false x) ∧ D (cons true x)

variable {D U : Domain}

theorem pair_open (o : IsOpen D) : IsOpen (pair D) := by
  intro x h
  obtain ⟨n,a⟩ := o.prepend false _ h.1
  obtain ⟨m,b⟩ := o.prepend true _ h.2
  exact ⟨n+m,fun y q => ⟨a _ (Near.mono q (by omega)), b _ (Near.mono q (by omega))⟩⟩

theorem pair_dense (d : Dense D) (o : IsOpen D) : Dense (pair D) :=
  (d.prepend false).inter (o.prepend false) (d.prepend true)

theorem pair_invariant (s : Invariant D) : Invariant (pair D) := by
  intro x h
  have a := s _ h.1
  have b := s _ h.2
  rw [next_cons] at a b
  cases e : x.val 0 || x.val 1 <;> rw [e] at a b
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

/-- At these points membership of U is determined by a finite prefix. -/
def clear (U : Domain) : Domain :=
  fun x => ∃ n, ∀ y, Near n x y → (U y ↔ U x)

theorem clear_dense (o : IsOpen U) : Dense (clear U) := by
  intro n x
  by_cases h : ∃ y, Near n x y ∧ U y
  · obtain ⟨y,q,d⟩ := h
    obtain ⟨m,v⟩ := o _ d
    exact ⟨y,q,m,fun z e => ⟨fun _ => d, fun _ => v _ e⟩⟩
  · exact ⟨x,Near.refl _ _,n,fun y e =>
       ⟨fun p => False.elim (h ⟨y,e,p⟩),fun p => False.elim (h ⟨x,Near.refl _ _,p⟩)⟩⟩

theorem clear_invariant (s : Invariant U) : Invariant (clear U) := by
  have prev (x : X) (h : clear U (next x)) : clear U x := by
    obtain ⟨n,v⟩ := h
    refine ⟨n+2,fun y e => ?_⟩
    have a := v _ (Near.next e)
    exact ⟨fun u => s.prev (a.mp (s _ u)), fun u => s.prev (a.mpr (s _ u))⟩
  have loop (k : Nat) (x : X) (h : clear U (steps x k)) : clear U x := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih (prev _ h)
  intro x h
  obtain ⟨p,hp,e⟩ := periodic x
  cases p with
  | zero => omega
  | succ p => exact loop p (next x) (by rwa [steps_next,e])

/-- A test with a locally readable, invariant natural number on a dense open domain. -/
structure Mark where
  D : Domain
  score : X → Nat
  dense : Dense D
  stable : Invariant D
  read : ∀ x, D x → ∃ n, ∀ y, Near n x y → D y ∧ score y = score x
  fixed : ∀ x, D x → score (next x) = score x

theorem Mark.isOpen (m : Mark) : IsOpen m.D := by
  intro x h
  obtain ⟨n,a⟩ := m.read _ h
  exact ⟨n,fun y e => (a _ e).1⟩

open Classical in
noncomputable def test (U : Domain) (o : IsOpen U) (s : Invariant U) : Mark where
  D := clear U
  score x := if U x then 1 else 0
  dense := clear_dense o
  stable := clear_invariant s
  read := by
    rintro x ⟨n,h⟩
    refine ⟨n,fun y e => ⟨⟨n,fun z v => (h _ (Near.trans e v)).trans (h _ e).symm⟩,?_⟩⟩
    simp [h _ e]
  fixed := by
    intro x _
    simp [show U (next x) ↔ U x from ⟨s.prev,s _⟩]

/-- The test distinguishes both extensions and is readable on both. -/
def apart (m : Mark) : Domain :=
  fun x => pair m.D x ∧ m.score (cons false x) ≠ m.score (cons true x)

theorem apart_open (m : Mark) : IsOpen (apart m) := by
  rintro x ⟨⟨d,e⟩,u⟩
  obtain ⟨n,a⟩ := m.read _ d
  obtain ⟨r,b⟩ := m.read _ e
  refine ⟨n+r,fun y q => ?_⟩
  have k := a _ (Near.mono (Near.cons false q) (by omega))
  have l := b _ (Near.mono (Near.cons true q) (by omega))
  exact ⟨⟨k.1,l.1⟩,by rw [k.2,l.2]; exact u⟩

theorem apart_invariant (m : Mark) : Invariant (apart m) := by
  intro x h
  have a := m.fixed _ h.1.1
  have b := m.fixed _ h.1.2
  rw [next_cons] at a b
  refine ⟨pair_invariant m.stable _ h.1, ?_⟩
  cases e : x.val 0 || x.val 1 <;> rw [e] at a b
  · exact fun q => h.2 (a.symm.trans (q.trans b))
  · exact fun q => h.2 (a.symm.trans (q.symm.trans b))

/-- Some invariant test distinguishes the extra bit. -/
def Split : Domain := fun x => ∃ m, apart m x

theorem split_open : IsOpen Split := by
  rintro x ⟨m,h⟩
  obtain ⟨n,a⟩ := apart_open m x h
  exact ⟨n,fun y q => ⟨m,a y q⟩⟩

theorem split_invariant : Invariant Split := by
  rintro x ⟨m,h⟩
  exact ⟨m,apart_invariant m x h⟩

theorem split_of_clear (o : IsOpen U) (s : Invariant U) {x : X}
    (h : pair (clear U) x) (different : ¬ (U (cons false x) ↔ U (cons true x))) :
    Split x := by
  classical
  refine ⟨test U o s,h,?_⟩
  change (if U (cons false x) then 1 else 0 : Nat) ≠ (if U (cons true x) then 1 else 0)
  split <;> split <;> first | decide | exact False.elim (different (by simp_all))

theorem no_split (tr : Transitive) (x : X) : ¬ Split x := by
  rintro ⟨m,⟨a,b⟩,u⟩
  obtain ⟨n,h⟩ := m.read _ a
  obtain ⟨r,v⟩ := m.read _ b
  obtain ⟨y,t,e,g⟩ := tr n r (cons false x) (cons true x)
  have p := h _ e
  have j := v _ g
  have same (k : Nat) : m.score (steps y k) = m.score y := by
    induction k with
    | zero => rfl
    | succ k ih => exact (m.fixed _ (m.stable.steps p.1 k)).trans ih
  exact u (p.2.symm.trans ((same t).symm.trans j.2))

theorem transitive_of_no_split (none : ∀ x, ¬ Split x) : Transitive := by
  apply LocalFlip.transitive
  intro n x
  let U : Domain := fun y => ∃ t, Near (n+1) (cons true x) (steps y t)
  have o : IsOpen U := by
    rintro y ⟨t,h⟩
    exact ⟨n+1+2*t,fun z e => ⟨t,Near.trans h (Near.steps e)⟩⟩
  have s : Invariant U := by
    rintro y ⟨t,h⟩
    cases t with
    | zero =>
      obtain ⟨p,hp,r⟩ := periodic y
      cases p with
      | zero => omega
      | succ p => exact ⟨p,by rw [steps_next,r]; exact h⟩
    | succ t => exact ⟨t,by rwa [steps_next]⟩
  by_cases a : ∃ y, Near (n+1) (cons false x) y ∧ U y
  · obtain ⟨y,e,t,h⟩ := a
    have f : cons false (tail y) = y := by
      have j : false = y.val 0 := e 0 (by omega)
      rw [j,cons_tail]
    have k : tail (steps y t) = steps (tail y) t := by
      clear h
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg next ih
    exact ⟨tail y,t,Near.tail e,by rw [← k]; exact Near.tail h,by rw [f]; exact (h 0 (by omega)).symm⟩
  · have v : U (cons true x) := ⟨0,Near.refl _ _⟩
    have b : ¬ U (cons false x) := fun h => a ⟨_,Near.refl _ _,h⟩
    have j : pair (clear U) x :=
      ⟨⟨n+1,fun y e => ⟨fun d => False.elim (a ⟨y,e,d⟩),fun d => False.elim (b d)⟩⟩,
       ⟨n+1,fun y e => ⟨fun _ => v,fun _ => ⟨0,e⟩⟩⟩⟩
    exact False.elim (none x (split_of_clear o s j (fun k => b (k.mpr v))))

theorem transitive_iff : Transitive ↔ ∀ x, ¬ Split x :=
  ⟨no_split,transitive_of_no_split⟩

end Rule30.Transit.Cuts
