import Rule30.CopperGuardSuffixCover

/-!
A terminating search for either outcome using finite advice.  The search
itself only evaluates the stream through the current finite time.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}

variable (d : Filter m) (xs : List (Entry m)) (x : Entry m)

def reject (t : Nat) : Bool := decide (x.start≤t) &&
  xs.any fun y => decide (y.start≤t) && (path d x t == path d y t)

def classify (t : Nat) : Option Bool :=
  if reject d xs x t then some false else
  if (path d x t).isNone then some true else none

theorem matched :
    (∃ t, reject d xs x t=true) ↔ ∃ y∈xs, Meets d x y := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨t,a,y,v,b,e⟩
    exact ⟨y,v,t,a,b,e⟩
  rintro ⟨y,v,t,a,b,e⟩
  exact ⟨t,a,y,v,b,e⟩

def Solves (f : Nat → Option Bool) (goal : Prop) :=
  (∃ t b, f t=some b) ∧ ∀ t b, f t=some b → (b=true ↔ goal)

theorem negative (s : ∀ y∈xs, ¬Hit d y)
    (c : ¬Hit d x → ∃ y∈xs, Meets d x y) :
    ¬Hit d x ↔ ∃ t, reject d xs x t=true := by
  rw [matched]
  constructor
  · exact c
  rintro ⟨y,v,e⟩ h
  exact s y v (carries d x y e h)

theorem solves (a : ¬Hit d x ↔ ∃ t, reject d xs x t=true) :
    Solves (classify d xs x) (Hit d x) := by
  constructor
  · by_cases h : Hit d x
    · obtain ⟨t,g⟩ := h
      have l : reject d xs x t≠true := fun z => a.mpr ⟨t,z⟩ ⟨t,g⟩
      exact ⟨t,true,by rw [classify,if_neg l,g]; rfl⟩
    obtain ⟨t,g⟩ := a.mp h
    exact ⟨t,false,by rw [classify,if_pos g]⟩
  intro t b h
  unfold classify at h
  split at h
  · rename_i u
    have n := a.mpr ⟨t,u⟩
    simp only [Option.some.injEq] at h
    simp [←h,n]
  split at h
  · rename_i u
    have p : Hit d x := ⟨t,Option.isNone_iff_eq_none.mp u⟩
    simp only [Option.some.injEq] at h
    simp [←h,p]
  contradiction

theorem certificate : ∃ zs : List (Entry m), zs.length≤m ∧ ∀ x,
    (¬Hit d x ↔ ∃ t, reject d zs x t=true) ∧ Solves (classify d zs x) (Hit d x) := by
  obtain ⟨zs,h,s,c⟩ := cover d
  exact ⟨zs,h,fun y => ⟨negative d zs y s (c y),solves d zs y (negative d zs y s (c y))⟩⟩

end Rule30.Copper.GuardSuffix
