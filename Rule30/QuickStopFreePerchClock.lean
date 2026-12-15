import Rule30.QuickStopFreePerchSight

/-! Align the observation using only a fixed word on site 3.
The word also rules out a pending issue during the first three
cycles, even when the observation starts late in the orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Perch

def Clock (x : Row) (t : Nat) := ∀ r<66, run x (t+r) 3=idle r

variable {x : Row} {t j : Nat}

private theorem align (v : ∀ r<4,idle (t+r)=idle r) : t%11=0 := by
  have g : ∀ i : Fin 11,(∀ j : Fin 4,idle (i.val+j.val)=idle j.val) → i.val=0 := by
    decide +kernel
  refine g ⟨t%11,by omega⟩ ?_
  intro j
  dsimp only
  rw [←v j.val j.isLt]
  unfold idle
  rw [show (t%11+j.val)%11=(t+j.val)%11 by omega]

private theorem delayed (a : Primed x) (c : Clock x t) (f : First (issued x) j) :
    t+3<arrival x j := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨d,l,h⟩ := (a.break_at f).2.2 _ e
  rw [Nat.add_assoc t 3,Nat.add_assoc t (3+d),
    c _ (by omega),c _ (by omega),period] at h
  exact h rfl

theorem Clock.sync (a : Primed x) (c : Clock x t) :
    t%11=0 ∧ ∀ i<t/11+3,issued x i=false := by
  by_cases h : ∃ i,issued x i=true
  · obtain ⟨j,f⟩ := earliest h
    have l := delayed a c f
    have m := (a.break_at f).1
    have e : t%11=0 := align (by
      intro r u
      exact (m (t+r) (by omega)).symm.trans (c r (by omega)))
    refine ⟨e,?_⟩
    have d : t+65<arrival x j := by
      apply Nat.lt_of_not_ge
      intro n
      have b := c (arrival x j-t) (by omega)
      rw [show t+(arrival x j-t)=arrival x j by omega,idle,
        show (arrival x j-t)%11=arrival x j%11 by omega] at b
      have p := a.armed.loss (a.first f)
      exact Bool.false_ne_true (p.1.symm.trans (b.trans p.2.1)).symm
    have y := duration_two f
    exact fun i u => f.2 i (by omega)
  have p (i : Nat) := Bool.eq_false_iff.mpr (show issued x i≠true from fun v => h ⟨_,v⟩)
  refine ⟨align ?_,fun i _ => p i⟩
  intro r u
  exact (a.running (k:=t+4) (fun i _ => p i) (t:=t+r) (by omega)).symm.trans (c _ (by omega))

end Rule30.Quick.Stop.Free.Port.Perch
