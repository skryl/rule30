import Rule30.TrackQuorumDFAEdge

/-! Number the waiting states in order of removal. At each removal
some letter goes out of the remaining set. Its destination is therefore
either the exit or a previously numbered waiting state. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {M : Reader α} {s pool : List α} {k : Nat}

theorem peel (all : ∀x∈s,Live M x) (l : 0<s.length) :
    ∃x∈s,∃b,M.step x b∉s := by
  classical
  apply Classical.byContradiction
  intro a
  have stable (x : α) (g : x∈s) (v : List Bool) : walk M x v∈s := by
    induction v generalizing x with
    | nil => exact g
    | cons b v ih =>
      exact ih (M.step x b) (Classical.byContradiction (fun d => a ⟨x,g,b,d⟩))
  obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos l)
  obtain ⟨w,e⟩ := (all x List.mem_cons_self).2
  exact (all _ (stable x List.mem_cons_self w)).1 e

theorem number (all : ∀x∈s,Live M x) (l : s.length≤k) :
    ∃f : α → Nat,
      (∀x∈s,1≤f x ∧ f x≤k) ∧
      (∀x∈s,∀y∈s,f x=f y → x=y) ∧
      (∀x∈s,∃b,M.step x b∈s → f (M.step x b)<f x) := by
  classical
  induction k generalizing s with
  | zero =>
    have z : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨fun _ => 0,by simp [z]⟩
  | succ k ih =>
    by_cases v : s=[]
    · exact ⟨fun _ => 0,by simp [v]⟩
    have e : 0<s.length := List.length_pos_iff.mpr v
    obtain ⟨q,m,b,d⟩ := peel all e
    obtain ⟨r,a,j,g⟩ := ih (s:=s.erase q)
      (fun x h => all x (List.erase_subset h)) (by rw [List.length_erase_of_mem m];omega)
    let f := fun x => if x=q then 1 else r x+1
    have small (x : α) (h : x∈s) (n : x≠q) : x∈s.erase q :=
      (List.mem_erase_of_ne n).mpr h
    refine ⟨f,?_,?_,?_⟩
    · intro x h
      by_cases c : x=q
      · simp [f,c]
      have := a x (small x h c)
      rw [show f x=r x+1 from if_neg c]
      omega
    · intro x h y t z
      by_cases c : x=q
      · by_cases w : y=q
        · exact c.trans w.symm
        have := a y (small y t w)
        simp only [f,if_pos c,if_neg w] at z
        omega
      by_cases w : y=q
      · have := a x (small x h c)
        simp only [f,if_neg c,if_pos w] at z
        omega
      exact j x (small x h c) y (small y t w) (by simpa [f,c,w] using z)
    intro x h
    by_cases c : x=q
    · subst x;exact ⟨b,fun t => False.elim (d t)⟩
    obtain ⟨u,z⟩ := g x (small x h c)
    refine ⟨u,fun t => ?_⟩
    have := a x (small x h c)
    by_cases w : M.step x u=q
    · simp only [f,if_pos w,if_neg c];omega
    have := z (small _ t w)
    simp only [f,if_neg w,if_neg c]
    omega

theorem ranking (cap : Covers M pool) (l : pool.length≤5) :
    ∃f : α → Nat,
      (∀x,Live M x → Label (f x)) ∧
      (∀x y,Live M x → Live M y → f x=f y → x=y) ∧
      (∀x,Live M x → ∃b,Live M (M.step x b) → f (M.step x b)<f x) := by
  obtain ⟨s,_,d,e⟩ := waiting M pool
  have m (x : α) (h : Live M x) := (e x).mpr ⟨cap x h,h⟩
  obtain ⟨f,a,j,g⟩ := number (s:=s) (M:=M) (k:=5)
    (fun x t => ((e x).mp t).2) (by omega)
  refine ⟨f,fun x h => a x (m x h),fun x y h t => j x (m x h) y (m y t),?_⟩
  intro x h
  obtain ⟨b,z⟩ := g x (m x h)
  exact ⟨b,fun t => z (m _ t)⟩

end Rule30.TrackQuorum.DFA.Five
