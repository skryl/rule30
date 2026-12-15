import Rule30.QuickStopFreeGap

/-! The clock cannot settle to any positive period shorter
than 22 after the break. In particular the every-tick single
column test is equivalent to the live five-cell predicate. -/
namespace Rule30.Quick.Stop.Free

variable {x : Row} {t k d : Nat}

private theorem skew : ∀ i j : Fin 11,j.val≠0 → ¬∀ u : Fin 11,
    let p := (i.val+u.val)%11
    let q := (i.val+u.val+j.val)%11
    (p≠1 ∧ p≠3 ∧ p≠8 ∧ p≠10) → (q≠1 ∧ q≠3 ∧ q≠8 ∧ q≠10) →
    (0x20:Nat).testBit p=(0x20:Nat).testBit q := by
  decide +kernel

theorem Latched.skew_gap (h : Latched x) (a : d%11≠0) (t : Nat) :
    ∃ u,u<11 ∧ run x (t+u) 3≠run x (t+u+d) 3 := by
  apply Classical.byContradiction
  intro b
  refine skew ⟨t%11,by omega⟩ ⟨d%11,by omega⟩ a ?_
  rintro ⟨u,l⟩
  dsimp only
  rw [show (t%11+u)%11=(t+u)%11 by omega,
    show (t%11+u+d%11)%11=(t+u+d)%11 by omega]
  intro p q
  rw [←(h.read _).2 p,←(h.read _).2 q]
  exact Classical.byContradiction (fun v => b ⟨_,l,v⟩)

theorem Armed.lower (a : Armed x) (e : First (trial x) k) (g : 0<d)
    (f : ∀ j,t≤j → run x j 3=run x (j+d) 3) :
    d%11=0 ∧ 22≤d := by
  have y : d%11=0 := by
    apply Classical.byContradiction
    intro c
    obtain ⟨u,_,v⟩ := (a.fired e).skew_gap c t
    rw [←run_add,←run_add,←Nat.add_assoc] at v
    apply v
    simpa only [Nat.add_assoc] using f (11*k+33+t+u) (by omega)
  refine ⟨y,?_⟩
  by_cases p : d=11
  · subst d
    obtain ⟨u,_,q⟩ := a.irreversible e (t:=t+11*k+10) (by omega)
    exact False.elim (q (f _ (by omega)))
  omega

theorem Armed.exact_stop (a : Armed x) :
    (¬recovers x ↔ ∃ j,trial x j=true) ∧
    (¬cyclic x ↔ ∃ j,trial x j=true) ∧
    ((∃ t,reports x t) ↔ ∃ j,trial x j=true) ∧
    (∀ s : Signal,s.alarm.eventually x ↔ ∃ j,trial x j=true) := by
  by_cases y : ∃ j,trial x j=true
  · obtain ⟨j,f⟩ := earliest y
    have n : ¬recovers x := by
      rintro ⟨t,g⟩
      exact absurd (a.lower f (by decide : 0<11) g).2 (by decide)
    refine ⟨iff_of_true n y,iff_of_true (fun h => n ⟨0,fun t _ => h t⟩) y,?_,?_⟩
    · exact iff_of_true ⟨_,(a.word f).mpr rfl⟩ y
    intro s
    exact iff_of_true ⟨_,(a.spot s _).mpr ⟨j,f,rfl⟩⟩ y
  have steady (i : Nat) := a.through (k:=i+1) (t:=i)
    (fun r _ => Bool.eq_false_iff.mpr (fun q => y ⟨r,q⟩)) (by omega)
  have c : cyclic x := by intro t;rw [steady,steady,period]
  refine ⟨iff_of_false (not_not_intro ⟨0,fun t _ => c t⟩) y,
    iff_of_false (not_not_intro c) y,?_,?_⟩
  · apply iff_of_false _ y
    rintro ⟨t,h⟩
    obtain ⟨j,f,_⟩ := a.exact_word.mp h
    exact y ⟨j,f.1⟩
  intro s
  apply iff_of_false _ y
  rintro ⟨t,h⟩
  obtain ⟨j,f,_⟩ := (a.spot s t).mp h
  exact y ⟨j,f.1⟩

end Rule30.Quick.Stop.Free
