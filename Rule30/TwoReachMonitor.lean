import Rule30.TwoReachPoolCount

/-!
Finite negative advice for an arbitrary effective stream monitor.
The Boolean signal may be sampled on any time scale. A key is optional.
If two inputs show the same key at one interface, the existence of a
future signal agrees. A joint keyed interface is required only for
finite families of negative inputs. Even its date need not be supplied.
-/
namespace Rule30.Two.Reach.Monitor
variable {α : Type} {d : Nat}

def Hit (signal : α → Nat → Bool) (x : α) := ∃ t, signal x t=true

def Later (signal : α → Nat → Bool) (x : α) (t : Nat) :=
  ∃ j, t≤j ∧ signal x j=true

structure Device (α : Type) (d : Nat) where
  signal : α → Nat → Bool
  key : α → Nat → Option (Fin d)
  same : ∀ x y t a, key x t=some a → key y t=some a → Later signal x t → Later signal y t
  common : ∀ u : List α, (∀ x∈u, ¬Hit signal x) →
    ∃ t, ∀ x∈u, (key x t).isSome=true

namespace Device
variable (m : Device α d)

def meet (x y : α) (t : Nat) :=
  (m.key x t).isSome && decide (m.key x t=m.key y t)

theorem meet_iff (x y : α) (t : Nat) :
    m.meet x y t=true ↔ ∃ a, m.key x t=some a ∧ m.key y t=some a := by
  rw [meet,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨a,e⟩,h⟩
    exact ⟨a,e,h.symm.trans e⟩
  rintro ⟨a,e,h⟩
  exact ⟨⟨a,e⟩,e.trans h.symm⟩

def Separate (x y : α) := ¬∃ t, m.meet x y t=true

structure Advice (u : List α) : Prop where
  negative : ∀ y∈u, ¬Hit m.signal y
  covers : ∀ x, ¬Hit m.signal x → ∃ y∈u, ∃ t, m.meet x y t=true

/-- At a common interface all members must have distinct keys. -/
theorem packing (u : List α) (h : ∀ x∈u, ¬Hit m.signal x)
    (v : u.Pairwise m.Separate) : u.length≤d := by
  obtain ⟨t,g⟩ := m.common u h
  let k := fun x => m.key x t
  let keys := List.ofFn fun i : Fin d => some i
  have size : keys.length=d := List.length_ofFn
  have nodup : (u.map k).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ v
    intro x y e _ miss eq
    exact miss ⟨t,(Bool.and_eq_true _ _).mpr ⟨g x e,decide_eq_true eq⟩⟩
  rw [← size,← List.length_map (as:=u) (f:=k)]
  apply Pool.length_le nodup
  intro a e
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp e
  obtain ⟨i,f⟩ := Option.isSome_iff_exists.mp (g x l)
  exact List.mem_ofFn.mpr ⟨i,f.symm⟩

/-- The list is fixed once for the device. This proof does not
construct the list uniformly from an arbitrary program. -/
theorem basis : ∃ u : List α, u.length≤d ∧ m.Advice u := by
  have grow (k : Nat) (u : List α) (h : ∀ x∈u, ¬Hit m.signal x)
      (v : u.Pairwise m.Separate) (l : d≤u.length+k) :
      ∃ w : List α, w.length≤d ∧ m.Advice w := by
    induction k generalizing u with
    | zero =>
      refine ⟨u,m.packing _ h v,h,?_⟩
      intro x miss
      apply Classical.byContradiction
      intro f
      have g := m.packing (x::u)
        (by intro y e;rcases List.mem_cons.mp e with rfl|b;exact miss;exact h _ b)
        (List.pairwise_cons.mpr ⟨fun y b z => f ⟨y,b,z⟩,v⟩)
      rw [List.length_cons] at g
      omega
    | succ k ih =>
      by_cases e : ∃ x, ¬Hit m.signal x ∧ ∀ y∈u, m.Separate x y
      · obtain ⟨x,b,g⟩ := e
        exact ih (x::u)
          (by intro y r;rcases List.mem_cons.mp r with rfl|z;exact b;exact h _ z)
          (List.pairwise_cons.mpr ⟨g,v⟩) (by rw [List.length_cons];omega)
      refine ⟨u,m.packing _ h v,h,?_⟩
      intro x b
      exact Classical.byContradiction fun z =>
        e ⟨x,b,fun y v f => z ⟨y,v,f⟩⟩
  exact grow d [] (by simp) (by simp) (by simp)

def reject (u : List α) (x : α) (t : Nat) :=
  !(List.range t).any (m.signal x) && u.any (fun y => m.meet x y t)

def stop (u : List α) (x : α) (t : Nat) := m.signal x t || m.reject u x t

variable {m} {u : List α}

theorem rejects (a : m.Advice u) (x : α) (t : Nat) (e : m.reject u x t=true) :
    ¬Hit m.signal x := by
  rw [reject,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.any_eq_true] at e
  obtain ⟨g,y,l,f⟩ := e
  obtain ⟨z,r,s⟩ := (m.meet_iff _ _ _).mp f
  rintro ⟨j,h⟩
  by_cases b : j<t
  · exact g j (List.mem_range.mpr b) h
  obtain ⟨k,_,v⟩ := m.same _ _ _ _ r s ⟨j,by omega,h⟩
  exact a.negative y l ⟨k,v⟩

theorem negative_iff (a : m.Advice u) (x : α) :
    ¬Hit m.signal x ↔ ∃ t, m.reject u x t=true := by
  constructor
  · intro e
    obtain ⟨y,l,t,g⟩ := a.covers x e
    refine ⟨t,?_⟩
    rw [reject,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.any_eq_true]
    exact ⟨fun j _ f => e ⟨j,f⟩,y,l,g⟩
  rintro ⟨t,h⟩
  exact rejects a x t h

theorem total (a : m.Advice u) (x : α) : ∃ t, m.stop u x t=true := by
  by_cases e : Hit m.signal x
  · obtain ⟨t,h⟩ := e
    exact ⟨t,by simp [stop,h]⟩
  obtain ⟨t,h⟩ := (negative_iff a x).mp e
  exact ⟨t,by simp [stop,h]⟩

/-- Search uses no date oracle. The termination measure is proof-only. -/
def search (a : m.Advice u) (x : α) (t : Nat) (miss : ∀ j<t, m.stop u x j=false) :
    {n // m.stop u x n=true} :=
  if e : m.stop u x t=true then ⟨t,e⟩ else
    search a x (t+1) (by
      intro j l
      by_cases q : j=t
      · subst j;exact Bool.eq_false_iff.mpr e
      exact miss j (by omega))
termination_by Classical.choose (total a x)-t
decreasing_by
  have h := Classical.choose_spec (total a x)
  have z : t<Classical.choose (total a x) := by
    rcases Nat.lt_trichotomy t (Classical.choose (total a x)) with g|g|g
    · exact g
    · exact False.elim (e (g.symm ▸ h))
    exact False.elim (Bool.false_ne_true ((miss _ g).symm.trans h))
  omega

def answer (a : m.Advice u) (x : α) :=
  m.signal x (search a x 0 (by omega)).val

theorem correct (a : m.Advice u) (x : α) :
    answer a x=true ↔ Hit m.signal x := by
  let t := search a x 0 (by omega)
  constructor
  · exact fun h => ⟨t.val,h⟩
  intro h
  have e := t.property
  rw [stop,Bool.or_eq_true] at e
  exact e.resolve_right (fun v => rejects a x t.val v h)

theorem decision (m : Device α d) :
    ∃ (u : List α) (a : m.Advice u), u.length≤d ∧
      ∀ x, answer a x=true ↔ Hit m.signal x := by
  obtain ⟨u,l,a⟩ := m.basis
  exact ⟨u,a,l,correct a⟩

end Device
end Rule30.Two.Reach.Monitor
