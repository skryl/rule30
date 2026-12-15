import Rule30.QuickStopFreePort

/-! At site zero the break produces exactly one extra high.
The three-sample word 010 completes six ticks after the site
three alarm, even on the six-cell entrance. -/
namespace Rule30.Quick.Stop.Free.Trace

def beat (t : Nat) := (0x7c3:Nat).testBit (t%11)

def pulse (x : Row) (t : Nat) := ∃ k,First (trial x) k ∧ t=11*k+15

def mark (x : Row) (t : Nat) :=
  2≤t ∧ run x (t-2) 0=false ∧ run x (t-1) 0=true ∧ run x t 0=false

variable {x : Row} {t k : Nat}

private theorem table : ∀ b : Bool, ∀ s : Fin (cycles b),
    ∀ j : Fin (layer b s.val).size,
      1≤(layer b s.val).width ∧
      ((layer b s.val).get j.val).testBit 0=
        (beat s.val || decide (s.val=15)) := by
  decide +kernel

private theorem clock (a : Armed x) (l : t<cycles (hit x)) :
    run x t 0=(beat t || decide (t=15)) := by
  obtain ⟨j,m⟩ := (round a (Nat.le_of_lt l)).2
  obtain ⟨d,h⟩ := table (hit x) ⟨t,l⟩ j
  change 1≤(layer (hit x) t).width at d
  rw [←m,←Agree.truncate _ _ 0 d,low_bit _ (by decide)] at h
  exact h

theorem phase (v : pulse x t) : t%11=4 := by
  obtain ⟨_,_,h⟩ := v
  omega

theorem extra (a : Armed x) (v : pulse x t) : run x t 0=true ∧ beat t=false := by
  refine ⟨?_,by rw [beat,phase v];decide⟩
  obtain ⟨k,e,rfl⟩ := v
  rw [run_add,clock (a.visit e.2)
    (by rw [show hit (run x (11*k))=true from e.1];decide)]
  decide

theorem normal (a : Armed x) (v : ¬pulse x t) : run x t 0=beat t := by
  by_cases h : ∃ k,k≤t/11 ∧ trial x k=true
  · obtain ⟨k,u,w⟩ := h
    obtain ⟨j,e⟩ := earliest (p:=trial x) ⟨k,w⟩
    have l : j≤k := Nat.le_of_not_gt (fun m => Bool.false_ne_true ((e.2 k m).symm.trans w))
    by_cases d : t<11*j+33
    · have q := clock (a.visit e.2) (t:=t-11*j)
        (by rw [show hit (run x (11*j))=true from e.1];change _<33;omega)
      have m : t-11*j≠15 := fun g => v ⟨j,e,by omega⟩
      rw [←run_add,show 11*j+(t-11*j)=t by omega,beat,
        show (t-11*j)%11=t%11 by omega,decide_eq_false m,Bool.or_false] at q
      exact q
    have q := (((a.fired e).aligned (t/11-j-3)).loop.2 (t%11) (by omega)).1
    rw [←run_add,←run_add,show 11*j+33+(11*(t/11-j-3)+t%11)=t by omega] at q
    exact q
  have z (i : Nat) (u : i<t/11) : trial x i=false :=
    Bool.eq_false_iff.mpr (fun w => h ⟨_,by omega,w⟩)
  have q := clock (a.visit z) (t:=t%11) (by unfold cycles;split <;> omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega,beat,Nat.mod_mod,
    decide_eq_false (by omega),Bool.or_false] at q
  exact q

theorem high (a : Armed x) (e : beat t=true) : run x t 0=true := by
  by_cases v : pulse x t
  · exact (extra a v).1
  exact (normal a v).trans e

theorem changed (a : Armed x) : run x t 0≠beat t ↔ pulse x t := by
  constructor
  · exact fun v => Classical.byContradiction (fun h => v (normal a h))
  intro v
  rw [(extra a v).1,(extra a v).2]
  decide

theorem single (a : Armed x) : mark x t ↔ ∃ j,First (trial x) j ∧ t=11*j+16 := by
  constructor
  · rintro ⟨l,b,c,d⟩
    have q : pulse x (t-1) := by
      apply Classical.byContradiction
      intro n
      rw [normal a n] at c
      have z : ∀ i : Fin 11, beat (i.val+1)=true →
          beat i.val=true ∨ beat (i.val+2)=true := by decide +kernel
      have g : beat (t-2)=true ∨ beat t=true := by
        specialize z ⟨(t-2)%11,by omega⟩
        dsimp only [beat] at c z ⊢
        rw [show ((t-2)%11+1)%11=(t-1)%11 by omega,Nat.mod_mod,
          show ((t-2)%11+2)%11=t%11 by omega] at z
        exact z c
      rcases g with p|p
      · exact Bool.false_ne_true (b.symm.trans (high a p))
      exact Bool.false_ne_true (d.symm.trans (high a p))
    obtain ⟨j,e,h⟩ := q
    exact ⟨j,e,by omega⟩
  rintro ⟨j,e,rfl⟩
  refine ⟨by omega,?_,(extra a ⟨j,e,by omega⟩).1,?_⟩
  · rw [normal a (fun h => by have := phase h;omega),beat,
      show (11*j+16-2)%11=3 by omega]
    decide
  rw [normal a (fun h => by have := phase h;omega),beat,
    show (11*j+16)%11=5 by omega]
  decide

theorem alarm (a : Armed x) : mark x t ↔ 6≤t ∧ reports x (t-6) := by
  rw [single a,a.exact_word]
  constructor
  · rintro ⟨j,e,rfl⟩
    exact ⟨by omega,j,e,by omega⟩
  rintro ⟨l,j,e,q⟩
  exact ⟨j,e,by omega⟩

theorem primed (a : Port.Primed x) : mark x t ↔
    ∃ j, First (Port.issued x) j ∧ t=Port.arrival x j+6 := by
  rw [alarm a.armed,a.exact.2.2.2]
  constructor
  · rintro ⟨l,j,e,q⟩
    exact ⟨j,e,by omega⟩
  rintro ⟨j,e,rfl⟩
  exact ⟨by omega,j,e,by omega⟩

end Rule30.Quick.Stop.Free.Trace
