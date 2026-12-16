import Rule30.ForwardLoomBobbinSealLeft

/-! Soundness of the two half-tests. Once the increment queue is
settled, its phase is unchanged by further pops. An empty increment
also stays empty. Both parts of the verdict persist. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Action (act below)
open Clone (Node Ready gen)
set_option Elab.async false

variable {s : Tape} {u v : Node} {n : Nat}

theorem balanced (e : u.2=[]) (h : fits u.1 v.1=true)
    (d : v.2≠[] → fits (prev v.1) v.1=false) : Bridge u v := by
  intro s w f g
  rw [e,List.append_nil] at g
  exact ⟨w,Nat.le_refl _,g.symm,by rw [f];exact ⟨h,d⟩⟩

theorem impossible (h : blocked u=true) : Bridge u v :=
  fun _ _ e f => False.elim (blocked.impossible h e f)

theorem left_ok (d : v.2≠[] → fits (prev v.1) v.1=false)
    (h : testLeft v.1 n u=true) : Bridge u v := by
  induction n generalizing u with
  | zero =>
    rw [testLeft,Bool.or_eq_true] at h
    rcases h with b|b
    · exact impossible b
    rw [Bool.and_eq_true,beq_iff_eq] at b
    exact balanced b.1 b.2 d
  | succ n ih =>
    rw [testLeft] at h
    split at h
    · rename_i f
      exact balanced (beq_iff_eq.mp f) h d
    rw [Bool.or_eq_true] at h
    rcases h with b|b
    · exact impossible b
    exact (ih b).lift

theorem judged (h : judge u v=true) : Bridge u v := by
  rw [judge,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,
    beq_iff_eq,beq_iff_eq,Bool.not_eq_true'] at h
  have d : v.2≠[] → fits (prev v.1) v.1=false := fun f => h.1.resolve_left f
  rcases h.2 with b|b
  · intro s w _ _
    exact ⟨[],Nat.zero_le _,Clone.empty _,by rw [Verdict,fits,b];exact ⟨rfl,d⟩⟩
  exact left_ok d b

theorem Verdict.more (h : Verdict s v) (r : Ready v) : Verdict s (Clone.step v) := by
  rcases v with ⟨q,_|⟨d,w⟩⟩
  · exact h
  obtain ⟨m,c,b⟩ := r
  change Clone.enabled m (d::w)=true at b
  rw [Clone.enabled,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at b
  have f := (Clone.letter c d b.1).1
  change act [d] q=q at f
  rw [Clone.step_eq,f]
  exact ⟨h.1,fun _=>h.2 (by simp)⟩

theorem Verdict.run (h : Verdict s v) (r : Ready v) (n : Nat) :
    Verdict s (Clone.run v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.more (r.persists n)

theorem gen_run (v : Node) (k : Nat) : ∃n, gen v k=Clone.run v n := by
  induction k generalizing v with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,e⟩ := ih (Clone.advance v)
    exact ⟨v.2.length+j,by rw [Clone.run_add,Clone.consume,gen,e]⟩

theorem gen_step (v : Node) (k : Nat) :
    ∃n, gen (Clone.step v) k=Clone.run (gen v k) n := by
  induction k generalizing v with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    rw [gen,gen]
    obtain ⟨m,f⟩ := Clone.commute v
    rw [f]
    clear f
    induction m with
    | zero => exact ⟨0,rfl⟩
    | succ m hm =>
      obtain ⟨j,e⟩ := hm
      obtain ⟨n,g⟩ := ih (Clone.run (Clone.advance v) m)
      exact ⟨j+n,by rw [Clone.run,g,e,Clone.run_add]⟩

theorem Bridge.right (h : Bridge u v) (r : Ready v) (n : Nat) :
    Bridge u (gen v n) := by
  intro s w e f
  obtain ⟨x,d,g,j⟩ := h _ _ e f
  obtain ⟨m,b⟩ := gen_run v n
  exact ⟨x,d,g,by rw [b];exact j.run r m⟩

theorem right_ok (h : testRight u n v=true) : Bridge u (gen v n) := by
  induction n generalizing v with
  | zero => exact judged h
  | succ n ih =>
    rw [testRight] at h
    split at h
    · rename_i e
      exact (judged h).right (Clone.accept_ok _ e) _
    exact ih h

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
