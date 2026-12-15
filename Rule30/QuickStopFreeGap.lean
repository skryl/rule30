import Rule30.QuickStopFreeSpot

/-! From the exact break onward, every 45-sample window has
a discrepancy eleven ticks apart. The fixed eastern cap imposes
no requirement on later values of the five trial cells. -/
namespace Rule30.Quick.Stop.Free

private theorem classify (f : Nat → Bool)
    (e : ∀ d<11,d≠1 ∧ d≠3 ∧ d≠8 ∧ d≠10 → f d=(0x20:Nat).testBit d) :
    ∃ j,j<16 ∧ ∀ d<11,f d=Filter.pattern j d := by
  let j := (f 1).toNat+2*(f 3).toNat+4*(f 8).toNat+8*(f 10).toNat
  have z : j<16 ∧ j.testBit 0=f 1 ∧ j.testBit 1=f 3 ∧ j.testBit 2=f 8 ∧ j.testBit 3=f 10 := by
    unfold j
    generalize f 1=a;generalize f 3=b;generalize f 8=c;generalize f 10=g
    cases a <;> cases b <;> cases c <;> cases g <;> decide
  refine ⟨j,z.1,?_⟩
  intro d l
  by_cases a : d=1
  · subst d;exact z.2.1.symm
  by_cases b : d=3
  · subst d;exact z.2.2.1.symm
  by_cases c : d=8
  · subst d;exact z.2.2.2.1.symm
  by_cases g : d=10
  · subst d;exact z.2.2.2.2.symm
  rw [e d l ⟨a,b,c,g⟩,Filter.pattern]
  all_goals omega

private theorem disagree (x : Row)
    (dx : ∀ t<35,run x t 2=(0x7af:Nat).testBit (t%11))
    (dy : ∀ t<11,t≠1 ∧ t≠3 ∧ t≠8 ∧ t≠10 → run x t 3=(0x20:Nat).testBit t) :
    ∃ d,d<24 ∧ run x d 3≠run x (d+11) 3 := by
  apply Classical.byContradiction
  intro h
  have same (t : Nat) (u : t<35) : run x t 3=run x (t%11) 3 := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases l : t<11
      · rw [Nat.mod_eq_of_lt l]
      have a : run x (t-11) 3=run x (t-11+11) 3 :=
        Classical.byContradiction (fun v => h ⟨_,by omega,v⟩)
      rw [Nat.sub_add_cancel (by omega)] at a
      rw [←a,ih _ (by omega) (by omega),show (t-11)%11=t%11 by omega]
  obtain ⟨j,l,e⟩ := classify (fun t => run x t 3) dy
  exact Filter.impossible l dx fun t u => (same t u).trans (e _ (by omega))

variable {x : Row} {t k : Nat}

private theorem interim : ∀ d : Fin 11, ∀ i : Fin (layer true (22+d.val)).size,
    let s := layer true (22+d.val)
    let z := s.get i.val
    4≤s.width ∧ z.testBit 2=(0x7af:Nat).testBit d.val ∧
      (d.val≠0 ∧ d.val≠1 ∧ d.val≠3 ∧ d.val≠8 ∧ d.val≠10 →
        z.testBit 3=(0x20:Nat).testBit d.val) := by
  decide +kernel

private theorem lead (a : Armed x) (e : hit x=true) {d : Nat} (l : d<11) :
    run x (22+d) 2=(0x7af:Nat).testBit d ∧
      (d≠0 ∧ d≠1 ∧ d≠3 ∧ d≠8 ∧ d≠10 → run x (22+d) 3=(0x20:Nat).testBit d) := by
  have y := round a (t:=22+d) (by rw [e];change _≤33;omega)
  rw [e] at y
  obtain ⟨j,g⟩ := y.2
  have z := interim ⟨d,l⟩ j
  dsimp only at z
  have w := z.1
  have h := z.2
  rw [←g,←Agree.truncate _ _ 2 (by omega),←Agree.truncate _ _ 3 (by omega),
    low_bit _ (by decide),low_bit _ (by decide)] at h
  exact h

private theorem early (a : Armed x) (e : hit x=true) :
    ∃ d,d<24 ∧ run x (22+d) 3≠run x (22+d+11) 3 := by
  have h := a.latch e
  by_cases b : run x 22 3=true
  · have y := (h.read 0).2 (by decide)
    refine ⟨0,by decide,?_⟩
    rw [Nat.add_zero,b]
    change run x 33 3=false at y
    rw [y];decide
  have y := disagree (run x 22)
    (by
      intro t u
      rw [←run_add]
      by_cases q : t<11
      · rw [Nat.mod_eq_of_lt q];exact (lead a e q).1
      rw [show 22+t=33+(t-11) by omega,run_add,(h.read _).1,
        show (t-11)%11=t%11 by omega])
    (by
      intro t u l
      rw [←run_add]
      by_cases q : t=0
      · subst t;exact Bool.eq_false_iff.mpr b
      exact (lead a e u).2 ⟨q,l⟩)
  obtain ⟨d,l,g⟩ := y
  rw [←run_add,←run_add,←Nat.add_assoc] at g
  exact ⟨d,l,g⟩

theorem Latched.gap (h : Latched x) :
    ∃ d,d<24 ∧ run x d 3≠run x (d+11) 3 := by
  apply disagree
  · exact fun t _ => (h.read t).1
  intro t l e
  have y := (h.read t).2
  rw [Nat.mod_eq_of_lt l] at y
  exact y e

theorem Armed.irreversible (a : Armed x) (e : First (trial x) k) (l : 11*k+10≤t) :
    ∃ d,d<34 ∧ run x (t+d) 3≠run x (t+d+11) 3 := by
  have y := a.visit e.2
  by_cases q : t≤11*k+15
  · have g := (lead y e.1 (d:=4) (by decide)).2 (by decide)
    rw [←run_add] at g
    refine ⟨11*k+15-t,by omega,?_⟩
    rw [Nat.add_sub_of_le q,a.after e (by decide),show 11*k+15+11=11*k+(22+4) by omega,g]
    decide
  by_cases m : t≤11*k+22
  · obtain ⟨i,u,g⟩ := early y e.1
    rw [←run_add,←run_add,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at g
    refine ⟨11*k+22+i-t,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : t≤11*k+22+i)]
    exact g
  let j := (t-(11*k+33)+10)/11
  have u : t≤11*k+33+11*j ∧ 11*k+33+11*j≤t+10 := by unfold j;omega
  obtain ⟨i,g,v⟩ := ((a.fired e).aligned j).gap
  rw [←run_add,←run_add,←run_add,←run_add,←Nat.add_assoc] at v
  refine ⟨11*k+33+11*j+i-t,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤11*k+33+11*j+i)]
  simpa only [Nat.add_assoc] using v

end Rule30.Quick.Stop.Free
