import Rule30.CompassBellShoreTrace

/-!
Overlay raw heads on the carrier at their encoded addresses. This
specifies a receiver for a set of supplied records, not a generator
of an unknown future execution. The earliest active record controls
the first alarm without any assumption on the spacing after it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore

def Loaded (x : Row) (records : Entry → Prop) :=
  (∀ a, records a → x a.pin=a.head) ∧
  ∀ i, x i≠wall i → ∃ a, records a ∧ i=a.pin

def First (records : Entry → Prop) (a : Entry) :=
  records a ∧ a.hot ∧ ∀ b, records b → b.hot → a.stamp≤b.stamp

variable {x : Row} {records : Entry → Prop} {a : Entry}

theorem Loaded.change (l : Loaded x records) (i : Int) :
    x i≠wall i ↔ ∃ b, records b ∧ b.hot ∧ i=b.pin := by
  constructor
  · intro d
    obtain ⟨b,r,rfl⟩ := l.2 i d
    rw [l.1 b r] at d
    exact ⟨b,r,b.changes.mp d,rfl⟩
  rintro ⟨b,r,v,rfl⟩
  rw [l.1 b r]
  exact b.changes.mpr v

theorem Loaded.ready (l : Loaded x records) (f : First records a) : Ready x a.stamp := by
  intro i hi
  by_cases eq : x i=wall i
  · exact eq
  obtain ⟨b,r,v,e⟩ := (l.change i).mp eq
  have g := f.2.2 b r v
  unfold Entry.pin at e
  unfold port age at e hi
  omega

theorem Loaded.arrival (l : Loaded x records) (f : First records a) :
    Heard x a.receipt ∧ ∀ t<a.receipt, ¬Heard x t := by
  have r := l.ready f
  exact ⟨(a.detect r (l.1 a f.1)).mpr f.2.1,fun _ lo => r.no_early lo⟩

theorem Loaded.still (l : Loaded x records) (h : ¬∃ b, records b ∧ b.hot) :
    x=wall := by
  funext i
  by_cases e : x i=wall i
  · exact e
  obtain ⟨b,r,v,_⟩ := (l.change i).mp e
  exact False.elim (h ⟨b,r,v⟩)

theorem earliest (h : ∃ b, records b ∧ b.hot) : ∃ b, First records b := by
  obtain ⟨b,r,v⟩ := h
  suffices ∀ n, ∀ y : Entry, records y → y.hot → y.stamp=n →
      ∃ b, First records b from this b.stamp b r v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y r v date
    by_cases k : ∃ u : Entry, records u ∧ u.hot ∧ u.stamp<n
    · obtain ⟨u,a,c,le⟩ := k
      exact ih _ le u a c rfl
    exact ⟨y,r,v,fun b b₁ b₂ => Nat.le_of_not_lt
      (fun e => k ⟨b,b₁,b₂,by omega⟩)⟩

theorem Loaded.correct (l : Loaded x records) :
    (∃ t, Heard x t) ↔ ∃ b, records b ∧ b.hot := by
  constructor
  · rintro ⟨t,e⟩
    by_cases h : ∃ b, records b ∧ b.hot
    · exact h
    rw [l.still h] at e
    exact False.elim (absent _ e)
  intro h
  obtain ⟨b,f⟩ := earliest h
  exact ⟨b.receipt,(l.arrival f).1⟩

/-- A finite installation uses the literal head at each address.
Different records at the same address agree on that literal. -/
def install : List Entry → Row
  | [] => wall
  | a::l => fun i => if i=a.pin then a.head else install l i

theorem installed (l : List Entry) : Loaded (install l) (fun a => a∈l) := by
  induction l with
  | nil => exact ⟨fun _ h => by contradiction,fun _ h => False.elim (h rfl)⟩
  | cons a l ih =>
    constructor
    · intro b h
      simp only [install]
      split
      · rename_i e
        exact a.same_head e.symm
      rename_i e
      rcases List.mem_cons.mp h with rfl|h
      · exact False.elim (e rfl)
      exact ih.1 b h
    intro i h
    by_cases e : i=a.pin
    · exact ⟨a,List.mem_cons_self,e⟩
    simp only [install,if_neg e] at h
    obtain ⟨b,r,p⟩ := ih.2 i h
    exact ⟨b,List.mem_cons_of_mem _ r,p⟩

theorem finite (l : List Entry) :
    ∃ b : Nat, ∀ i : Int, i<0 ∨ ↑b≤i → install l i=wall i := by
  induction l with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+port a.stamp+1,?_⟩
    intro i lo
    simp only [install,if_neg (show i≠a.pin by unfold Entry.pin;omega)]
    exact h _ (by omega)

theorem contacts (l : List Entry) :
    (∃ t, Heard (install l) t) ↔ ∃ a∈l, a.hot := (installed l).correct

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
