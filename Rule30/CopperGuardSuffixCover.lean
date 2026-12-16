import Rule30.CopperGuardSuffix

/-!
Every forever-quiet path eventually merges with one of at most m representatives.
They are finite advice depending on the stream and the filter, never the input.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}

variable (d : Filter m) (xs : List (Entry m))

def Separate :=
  (∀ x∈xs, ¬Hit d x) ∧
  ∀ i j (a : i<xs.length) (b : j<xs.length), Meets d xs[i] xs[j] → i=j

def Missing := ∃ x, ¬Hit d x ∧ ∀ y∈xs, ¬Meets d x y

theorem extend (e : Separate d xs) (x : Entry m) (a : ¬Hit d x)
    (b : ∀ y∈xs, ¬Meets d x y) : Separate d (x::xs) := by
  constructor
  · intro y h
    rcases List.mem_cons.mp h with h|h
    · exact h.symm ▸ a
    exact e.1 _ h
  intro i j u v h
  cases i <;> cases j
  · rfl
  · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
    exact (b _ (List.getElem_mem _) h).elim
  · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
    exact (b _ (List.getElem_mem _) (symm _ _ _ h)).elim
  · simp only [List.getElem_cons_succ] at h
    exact congrArg Nat.succ (e.2 _ _ _ _ h)

def endTime : List (Entry m) → Nat
  | [] => 0
  | x::ys => x.start+endTime ys

theorem started {x : Entry m} (h : x∈xs) : x.start≤endTime xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [endTime]
    rcases List.mem_cons.mp h with h|h
    · rw [h]; omega
    have := ih h
    omega

theorem bound (e : Separate d xs) : xs.length≤m := by
  let color (x : Entry m) : Nat := match path d x (endTime xs) with
    | none => m
    | some i => i.val
  have state (i : Nat) (h : i<xs.length) : ∃ k : Fin m, path d xs[i] (endTime xs)=some k := by
    cases v : path d xs[i] (endTime xs) with
    | none => exact (e.1 _ (List.getElem_mem h) ⟨_,v⟩).elim
    | some k => exact ⟨k,rfl⟩
  apply Rotor.Front.Pair.Compass.Triad.numbers
    (fun i => if h : i<xs.length then color xs[i] else m) _ _
  · intro i h
    obtain ⟨z,g⟩ := state i h
    rw [dif_pos h]
    simp only [color,g]
    exact z.isLt
  intro i j a b eq
  obtain ⟨u,g⟩ := state i a
  obtain ⟨v,k⟩ := state j b
  rw [dif_pos a,dif_pos b] at eq
  simp only [color,g,k] at eq
  exact e.2 i j a b ⟨endTime xs,started xs (List.getElem_mem a),started xs (List.getElem_mem b),
    g.trans ((congrArg some (Fin.ext eq)).trans k.symm)⟩

theorem grow (n : Nat) (a : Separate d xs) (p : m<xs.length+n) :
    ∃ zs, Separate d zs ∧ ¬Missing d zs := by
  induction n generalizing xs with
  | zero => have := bound d xs a;omega
  | succ n ih =>
    by_cases e : Missing d xs
    · obtain ⟨x,u,v⟩ := e
      exact ih _ (extend d xs a x u v) (by rw [List.length_cons]; omega)
    exact ⟨xs,a,e⟩

theorem cover : ∃ zs : List (Entry m), zs.length≤m ∧ (∀ x∈zs, ¬Hit d x) ∧
    ∀ x, ¬Hit d x → ∃ y∈zs, Meets d x y := by
  have empty : Separate d [] := by simp [Separate]
  obtain ⟨zs,a,b⟩ := grow d [] (m+1) empty (by simp)
  refine ⟨zs,bound d zs a,a.1,?_⟩
  intro x h
  apply Classical.byContradiction
  intro u
  exact b ⟨x,h,fun y i q => u ⟨y,i,q⟩⟩

end Rule30.Copper.GuardSuffix
