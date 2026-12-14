import Rule30.CompassRadixBlock

/-!
Every eligible address inside the block must be adjacent to the
change from ones to zeros. At capacity no address in the block
is eligible.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

theorem localSlot {w m k i h : Nat} (a : m≤w) (b : k≤m) (u : i≤w) :
    eligible w (field w m k h) i ↔
      i<m ∧ ((sign w m h=false ∧ k≤i) ∨ (sign w m h=true ∧ i+1=k)) := by
  rw [eligible,withinBlock u,decide_eq_true_eq]
  by_cases x : i<m
  · rw [data _ _ _ _ (by omega),decide_eq_false_iff_not]
    by_cases e : k≤i
    · rw [edge e (by omega)]
      cases sign w m h <;> simp <;> omega
    by_cases f : i+1=k
    · rw [before b f]
      cases sign w m h <;> simp <;> omega
    simp [show i+1<k by omega];omega
  by_cases g : i<w
  · rw [mask _ _ _ _ (by omega) (by omega)];simp [x]
  simp [x,g]

theorem nextSlot {w m d : Nat} (a : m≤w) (b : d<m) (h : Nat) :
    let j := if sign w m h then m-d-1 else d
    j<m ∧ terminal w (block w m d h) j := by
  dsimp only [block,ones]
  cases e : sign w m h
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨b,(localSlot a (Nat.le_of_lt b) (by omega)).mpr ⟨b,.inl ⟨e,Nat.le_refl _⟩⟩,?_⟩
    intro i hi g
    have u := (localSlot a (Nat.le_of_lt b) (by omega)).mp g
    simp [e] at u;omega
  simp only [if_true]
  have v : m-d≤m := Nat.sub_le _ _
  refine ⟨by omega,(localSlot a v (by omega)).mpr ⟨by omega,.inr ⟨e,by omega⟩⟩,?_⟩
  intro i hi g
  have u := (localSlot a v (by omega)).mp g
  simp [e] at u;omega

theorem full {w m : Nat} (a : m≤w) (h : Nat) {i : Nat} (u : i≤w) :
    ¬eligible w (block w m m h) i := by
  rw [block,ones]
  cases e : sign w m h
  · simp [localSlot a (Nat.le_refl _) u,e]
  simp [localSlot a (Nat.zero_le _) u,e]

theorem upperSlot {w m : Nat} (a : m≤w) (k h i : Nat) :
    eligible w (field w m k h) (w+1+i) ↔ eligible (w+1) h i := by
  rw [eligible,raise a,beyond,Nat.add_assoc _ i 1,rest a,eligible]

theorem carrySlot {w m h j : Nat} (a : m≤w) (p : terminal (w+1) h j) :
    terminal w (block w m m h) (w+1+j) := by
  refine ⟨(upperSlot a _ _ _).mpr p.1,?_⟩
  intro i hi g
  by_cases u : i≤w
  · exact full a h u g
  have t := p.2 (i-(w+1)) (by omega)
  rw [show i=w+1+(i-(w+1)) by omega,block,upperSlot a] at g
  exact t g

end Rule30.Rotor.Front.Pair.Compass.Radix
