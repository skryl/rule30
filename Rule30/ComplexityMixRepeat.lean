import Rule30.ComplexityMixSelect

/-!
Choose b tests at once by halving the remaining failures each time.
The estimate also applies to a test assembled from several layers.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}


theorem allFin (i : Fin n) : i ∈ List.finRange n := by
  have e : i.val<(List.finRange n).length := by simp
  have h := List.getElem_mem e
  rw [List.getElem_finRange] at h
  exact h

theorem distinct (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,?_⟩
    · rintro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact i.succ_ne_zero e
    unfold List.Nodup at *
    rw [List.pairwise_map]
    simpa [Fin.succ_inj] using ih

def any (p : Fin n → Bool) := (List.finRange n).any p

theorem exists_iff (p : Fin n → Bool) : any p=true ↔ ∃i,p i=true := by
  unfold any
  simp [List.any_eq_true,allFin]

theorem split (p : Fin (n+1) → Bool) :
    any p=(p 0 || any (fun i : Fin n=>p i.succ)) := by
  unfold any
  rw [List.finRange_succ,List.any_cons,List.any_map]
  rfl

theorem failures (l : List α) (p q : α → Bool) :
    miss l (fun a=>p a || q a)=miss (miss l p) q := by
  simp only [miss,List.filter_filter,Bool.not_or]
  apply List.filter_congr
  intro a _
  rw [Bool.and_comm]

theorem amplify (valid : α → Prop) (trial : γ → α → Bool)
    (h : ∀l : List α,(∀a∈l,valid a) → ∃m,2*(miss l (trial m)).length ≤ l.length)
    (b : Nat) (l : List α) (ok : ∀a∈l,valid a) :
    ∃f : Fin b → γ, 2^b*(miss l (fun a=>any (fun i=>trial (f i) a))).length ≤ l.length := by
  induction b generalizing l with
  | zero =>
    exact ⟨Fin.elim0,by rw [Nat.pow_zero,Nat.one_mul];exact List.length_filter_le _ _⟩
  | succ b ih =>
    obtain ⟨m,j⟩ := h l ok
    obtain ⟨f,g⟩ := ih (miss l (trial m)) (fun a e=>ok a (failed.mp e).1)
    refine ⟨Fin.cases (motive:=fun _ => γ) m f,?_⟩
    simp only [split,Fin.cases_zero,Fin.cases_succ]
    rw [failures,Nat.pow_succ,Nat.mul_comm (2^b),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ g) j

theorem masks (u : α → Fin n → Bool) (b : Nat)
    (l : List α) (h : ∀a∈l,∃i,u a i=true) :
    ∃ms : Fin b → Fin n → Bool,
      2^b*(miss l (fun a=>any (fun r=>dot (List.finRange n) (u a) (ms r)))).length ≤ l.length := by
  apply amplify (fun a=>∃i,u a i=true) (fun m a=>dot (List.finRange n) (u a) m) _ b l h
  intro xs ok
  refine half _ (distinct n) _ _ ?_
  intro a e
  obtain ⟨i,j⟩ := ok a e
  exact ⟨i,allFin _,j⟩

theorem losses (l : List α) (p q : α → Bool) :
    (miss l q).length ≤ (miss l p).length+(miss (l.filter p) q).length := by
  unfold miss
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    cases e : p x <;> cases d : q x <;>
      simp only [List.filter_cons,e,d,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

end Rule30.Complexity.Uniform.Mix
