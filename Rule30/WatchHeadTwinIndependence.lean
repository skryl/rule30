import Rule30.WatchHeadTwinReturn

/-! At each covered length no observation of a single input letter
determines the verdict. The two available input letters can also
be arbitrarily far apart on the source tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin

private def shifts (n k i : Nat) (h : index n i+k≤4*n+1) :
    index (n+k) i=index n i+5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,index,ih (by omega),if_neg (by omega)]
    omega

theorem farther (n i : Nat) (l : i<2) :
    index (5*n+2) i=5*index n i := by
  have u : index n i≤4*n+1 := by
    have g := literal n (false,true) i l
    rw [List.getElem?_eq_getElem (by change i<2;omega : i<(input (false,true)).length)] at g
    have h := (List.getElem?_eq_some_iff.mp g).choose
    rw [length] at h
    omega
  let k := 4*n+1-index n i
  have e : index (n+k+1) i=0 := by
    rw [index,shifts n k i (by unfold k;omega),if_pos (by unfold k;omega)]
  rw [show 5*n+2=(n+k+1)+index n i by unfold k;omega,
    shifts _ _ _ (by rw [e];omega),e,Nat.zero_add]

theorem separated (d : Nat) :
    ∃ n, index n 0=0 ∧ d<index n 1 := by
  induction d with
  | zero => exact ⟨0,rfl,by decide⟩
  | succ d ih =>
    obtain ⟨n,a,b⟩ := ih
    exact ⟨5*n+2,by rw [farther _ _ (by decide),a],by rw [farther _ _ (by decide)];omega⟩

private theorem separate (n i : Nat) :
    (tape n (false,false))[i]?=(tape n (false,true))[i]? ∨
    (tape n (false,false))[i]?=(tape n (true,false))[i]? := by
  induction n generalizing i with
  | zero =>
    match i with
    | 0 => exact .inl rfl
    | _+1 => exact .inr rfl
  | succ n ih =>
    have f := ih (4*n+1)
    have g := ih (i-5)
    simp only [tape,earlier,group,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,length,
      show 4*n+2-1=4*n+1 by omega]
    match i with
    | 0 => rcases f with h|h <;> simp [h]
    | 1 => exact .inl rfl
    | 2 => exact .inl rfl
    | 3 => rcases f with h|h <;> simp [h]
    | 4 => exact .inl rfl
    | j+5 =>
      simp only [List.cons_append,List.nil_append,List.getElem?_cons_succ,
        List.getElem?_dropLast,length]
      simp only [Nat.add_sub_cancel] at g
      rcases g with h|h <;> simp [h]

theorem noSingle (n i : Nat) (f : Option Bool → Bool) :
    ¬∀ p, alarm.eventually (code.row (tape n p)) ↔ f (tape n p)[i]?=true := by
  intro e
  have u := mt (e (false,false)).mpr (reject n)
  rcases separate n i with h|h
  · rw [h] at u
    exact u ((e (false,true)).mp ⟨_,(hit n _ rfl).1⟩)
  rw [h] at u
  exact u ((e (true,false)).mp ⟨_,(hit n _ rfl).1⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
