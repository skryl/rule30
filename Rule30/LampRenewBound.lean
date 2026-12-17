import Rule30.LampRenewStrip

/-!
Every transfer of one leads to an overwrite of that same cell at
a transfer of one, within the next eight rounds including the start.
Until the overwrite the cell stays high at every round boundary.
-/
namespace Rule30.Quick.LampRenew

open LampNand (transferOf)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The positive word at each ordinary tick. -/
def raw (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick t (raw x t)

private theorem period (x n d : Nat) :
    raw x (8*n+d)=sweep (raw x (8*n)) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,raw,ih,sweep,tick,clock,clock,show (8*n+d)%8=d%8 by omega]

theorem round (x n : Nat) : raw x (8*n)=word x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,period,ih,word];rfl

variable {x y : Nat}

theorem enough (h : Agree x y 12) : changes x=changes y := by
  have g : Agree (Quick.next x) (Quick.next y) 4 := h.sweep
  unfold changes transferOf transfer enable augend addend
  rw [h 0 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),g 3 (by decide)]

private theorem initial (h : Ready x) (e : transferOf true x=true) :
    x%4096∈pool 0 := by
  rw [transferOf,Bool.and_eq_true,transfer,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',beq_iff_eq] at e
  have m : x%16=11 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 16=2^4 by decide,Nat.testBit_mod_two_pow]
    match i with
    | 0 => exact e.1.1.1
    | 1 => exact h.1.trans e.1.1.1
    | 2 => exact e.1.1.2
    | 3 => exact e.2
    | j+4 =>
      rw [decide_eq_false (by omega),Bool.false_and]
      exact (Nat.testBit_lt_two_pow (by
        have : 2^4≤2^(j+4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega : 11<2^(j+4))).symm
  rw [pool,List.mem_map]
  exact ⟨(x%4096)/16,List.mem_range.mpr (by omega),by omega⟩

private theorem truncated (x t : Nat) :
    tick t x % 4096=tick t (x%8192) % 4096 := by
  have p : Agree (tick t x) (tick t (x%8192)) 12 := (Agree.truncate x 13).tick _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 4096=2^12 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases g : i<12
  · rw [p i g]
  simp [g]

private theorem step (x t : Nat) (q : t%8=0 → changes x=false) :
    tick t x % 4096 ∈ children t (x%4096) := by
  have no : ¬(t%8=0 ∧ changes (x%4096)=true) := by
    intro v
    have e : changes x=true := (enough (Agree.truncate x 12)).trans v.2
    exact Bool.noConfusion (e.symm.trans (q v.1))
  rw [children,if_neg no,truncated x]
  have p : x%8192=x%4096 ∨ x%8192=x%4096+4096 := by omega
  rcases p with p|p <;> simp [p]

private theorem dedup (n : Nat) (xs ys : List Nat) (p : n∈xs ∨ n∈ys) :
    n∈List.eraseDups.loop xs ys := by
  induction xs generalizing ys with
  | nil => simpa [List.eraseDups.loop] using p
  | cons a xs ih =>
    rw [List.eraseDups.loop]
    cases e : ys.elem a
    · apply ih
      simp only [List.mem_cons] at p ⊢
      exact p.elim (fun q => q.elim (fun v => Or.inr (Or.inl v)) Or.inl)
        (fun q => Or.inr (Or.inr q))
    · apply ih
      rcases p with p|p
      · rcases List.mem_cons.mp p with d|d
        · subst n
          exact Or.inr (by simpa using e)
        exact Or.inl d
      exact Or.inr p

theorem survives (h : Ready x) (p : transferOf true x=true) (t : Nat)
    (no : ∀ i, 8*i<t → changes (word x i)=false) :
    raw x t % 4096∈pool t := by
  induction t with
  | zero => exact initial h p
  | succ t ih =>
    rw [pool,List.eraseDups,raw]
    apply dedup
    left
    rw [List.mem_flatMap]
    refine ⟨_,ih (fun i l => no i (by omega)),step _ _ ?_⟩
    intro e
    have a : raw x t=word x (t/8) := by rw [←round,show 8*(t/8)=t by omega]
    rw [a]
    exact no _ (by omega)

theorem someChange (h : Ready x) (p : transferOf true x=true) :
    ∃ i≤7, changes (word x i)=true := by
  apply Classical.byContradiction
  intro bad
  have a := survives h p 57 (fun i l => Bool.eq_false_iff.mpr (fun e => bad ⟨i,by omega,e⟩))
  rw [exhausted] at a
  exact List.not_mem_nil a

private theorem first (x n : Nat) (h : ∃ i≤n, changes (word x i)=true) :
    ∃ i≤n, changes (word x i)=true ∧ ∀ j<i, changes (word x j)=false := by
  induction n with
  | zero =>
    obtain ⟨i,l,e⟩ := h
    exact ⟨i,l,e,fun j hj => by omega⟩
  | succ n ih =>
    by_cases q : ∃ i≤n, changes (word x i)=true
    · obtain ⟨i,l,e⟩ := ih q
      exact ⟨i,by omega,e⟩
    obtain ⟨i,l,e⟩ := h
    exact ⟨i,l,e,fun j hj => Bool.eq_false_iff.mpr (fun v => q ⟨j,by omega,v⟩)⟩

theorem bound (h : Ready x) (p : transferOf true x=true) :
    ∃ i≤7, changes (word x i)=true ∧
      ∀ j≤i, enable (word x j)=true ∧ (word x j).testBit 3=true := by
  obtain ⟨i,l,e,n⟩ := first x 7 (someChange h p)
  refine ⟨i,l,e,?_⟩
  intro j r
  have m := survives h p (8*j) (fun k b => n k (by omega))
  rw [round] at m
  have a := List.all_eq_true.mp (held ⟨j,by omega⟩) _ m
  have c := Agree.truncate (word x j) 12
  rw [waiting,Bool.and_eq_true] at a
  exact ⟨(c 0 (by decide)).trans a.1,(c 3 (by decide)).trans a.2⟩

/-- A literal input attains the waiting bound. At the following
instruction the overwritten cell forces a low transfer. -/
theorem sharp :
    let z := 0x595d0e7b
    Ready z ∧ transferOf true z=true ∧
    (∀ i : Fin 7, changes (word z i.val)=false) ∧
    changes (word z 7)=true ∧ transferOf false (word z 8)=true := by
  decide +kernel

end Rule30.Quick.LampRenew
