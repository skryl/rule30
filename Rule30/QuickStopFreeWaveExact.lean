import Rule30.QuickStopFreeWave

/-! Every one of the twenty-one operands occurs at
the third return. Every one of the six listed positives
occurs on a first issue at the second return. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Wave

def witness : Nat → Nat
  | 2 => 33 | 10 => 150 | 15 => 4 | 23 => 38 | 34 => 306
  | 39 => 2084 | 42 => 57 | 49 => 112 | 55 => 2270 | 63 => 534
  | 74 => 15 | 79 => 0 | 87 => 58 | 97 => 4528 | 98 => 36
  | 106 => 143 | 111 => 17 | 113 => 7552 | 119 => 142
  | 125 => 1833 | 127 => 34 | _ => 0

def short : Nat → Nat
  | 7 => 1100 | 29 => 20144 | 39 => 480 | 45 => 289
  | 93 => 28848 | 125 => 265 | _ => 0

variable {i k u : Nat}

theorem produce (v : clear (key i) k=true) (h : sample (raw (key i) k)=u) :
    (∀ j<k,issued (row i 0) j=false) ∧ value (row i 0) k=u := by
  have a := (member i 0).1
  have b : Upper (row i 0) (27+11*k) (key i) := east _ _
  exact ⟨(a.path b (by decide) v).2.2,(a.prefix b (by decide) v (Nat.le_refl _)).trans h⟩

theorem produceHot (v : clear (key i) k=true) (h : sample (raw (key i) k)=u)
    (m : choose u≠0) : First (issued (row i 0)) k ∧ value (row i 0) k=u := by
  obtain ⟨p,b⟩ := produce v h
  refine ⟨⟨?_,p⟩,b⟩
  change decide (choose (value (row i 0) k)≠0)=true
  rw [b,decide_eq_true m]

set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

private theorem examples : ∀ u : Fin 128,cold u.val=true ∨ u.val=39 ∨ u.val=125 →
    clear (key (witness u.val)) 3=true ∧
    sample (raw (key (witness u.val)) 3)=u.val := by decide +kernel

theorem exact (l : u<128) :
    (∃ x : Row,Primed x ∧ (∀ j<3,issued x j=false) ∧ value x 3=u) ↔
    cold u=true ∨ u=39 ∨ u=125 := by
  constructor
  · rintro ⟨x,a,p,rfl⟩
    rcases classify a p (Nat.le_refl _) with g|g
    · exact Or.inl g.1
    exact Or.inr g.1
  intro m
  obtain ⟨v,h⟩ := examples ⟨u,l⟩ m
  exact ⟨_,(member _ _).1,produce v h⟩

def shorter (u : Nat) := u=7 ∨ u=29 ∨ u=39 ∨ u=45 ∨ u=93 ∨ u=125

private theorem examplesTwo : ∀ u : Fin 128,shorter u.val →
    clear (key (short u.val)) 2=true ∧
    sample (raw (key (short u.val)) 2)=u.val ∧ choose u.val≠0 := by
  unfold shorter
  decide +kernel

theorem exactTwo (l : u<128) :
    (∃ x : Row,Primed x ∧ First (issued x) 2 ∧ value x 2=u) ↔ shorter u := by
  constructor
  · rintro ⟨x,a,p,rfl⟩
    exact (second a p (Nat.le_refl _)).1
  intro m
  obtain ⟨v,h,r⟩ := examplesTwo ⟨u,l⟩ m
  exact ⟨_,(member _ _).1,produceHot v h r⟩

end Rule30.Quick.Stop.Free.Port.Map.Wave
