import Rule30.DoubleRelayBobbinWeaveRead

/-! A finite prefix of global decisions of length n is attained
by exactly one initial n-bit tape. This is a statement about the
family of tapes for one fixed source table. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false::·) ++ (words n).map (true::·)

private theorem contains (n : Nat) (w : Word) (h : w.length=n) : w∈words n := by
  induction n generalizing w with
  | zero => simp [words,List.eq_nil_of_length_eq_zero h]
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons a w =>
      have z := ih w (by simpa using h)
      cases a <;> simp [words,z]

private theorem repetition (w : List Word) (f : Nat → Word) (h : ∀k,f k∈w) :
    ∃i j,f i=f (i+j+1) := by
  induction w generalizing f with
  | nil => simpa using h 0
  | cons a w ih =>
    by_cases u : ∃k,f k=a
    · obtain ⟨k,d⟩ := u
      by_cases v : ∃j,f (k+j+1)=a
      · obtain ⟨j,b⟩ := v
        exact ⟨k,j,d.trans b.symm⟩
      have l (i : Nat) : f (k+i+1)∈w :=
        (List.mem_cons.mp (h _)).resolve_left (fun g => v ⟨i,g⟩)
      obtain ⟨i,j,e⟩ := ih (fun r => f (k+r+1)) l
      exact ⟨k+i+1,j,by rw [show k+i+1+j+1=k+(i+j+1)+1 by omega];exact e⟩
    exact ih f fun k => (List.mem_cons.mp (h k)).resolve_left (fun g => u ⟨k,g⟩)

private def feedback (p : Bool) (w : Word) : Nat → Word
  | 0 => w
  | k+1 => report p (feedback p w k) w.length

theorem onto (p : Bool) (w : Word) :
    ∃u : Word,u.length=w.length ∧ report p u w.length=w := by
  have l (i : Nat) : (feedback p w i).length=w.length := by
    cases i
    · rfl
    simp [feedback,report]
  obtain ⟨i,j,e⟩ := repetition (words w.length) (feedback p w) (fun k => contains _ _ (l k))
  have z (k : Nat) : feedback p w k=feedback p w (k+j+1) → w=feedback p w (j+1) := by
    induction k with
    | zero => rw [Nat.zero_add];exact id
    | succ k ih =>
      intro a
      apply ih
      rw [show k+1+j+1=k+j+1+1 by omega,feedback,feedback] at a
      exact distinguish p _ _ ((l k).trans (l _).symm) (by rw [l];exact a)
  exact ⟨feedback p w j,l j,(z i e).symm⟩

theorem full (p : Bool) (w : Word) :
    ∃u : Word,u.length=w.length ∧
      (∀j : Fin w.length,control p u (j.val+1)=w[j.val]) ∧
      ∀v : Word,v.length=w.length → report p v w.length=w → v=u := by
  obtain ⟨u,a,b⟩ := onto p w
  refine ⟨u,a,?_,?_⟩
  · intro j
    have h := congrArg (fun z => z[j.val]?) b
    simpa [report,List.getElem?_ofFn,j.isLt,List.getElem?_eq_getElem] using h
  intro v d e
  exact distinguish p _ _ (d.trans a.symm) (by rw [d,e,b])

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
