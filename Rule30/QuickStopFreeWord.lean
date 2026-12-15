import Rule30.QuickStopFreeLoss

/-! The last five samples suffice. The word 11101 occurs
exactly once on a positive trajectory and never on a negative. -/
namespace Rule30.Quick.Stop.Free

variable {x : Row} {k t : Nat}

private theorem clear (f : ∀ i≤t,run x i 3=idle i) : ¬reports x t := by
  rintro ⟨l,u,v,w,b,d⟩
  have a : ∀ i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by
    unfold idle;decide +kernel
  have h := a ⟨(t-4)%11,by omega⟩
  rw [f _ (by omega)] at u v w b d
  unfold idle at *
  simp only [Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at h
  exact h ⟨u,v,w,b,d⟩

theorem Armed.word (a : Armed x) (e : First (trial x) k) :
    reports x t ↔ t=11*k+10 := by
  constructor
  · intro g
    by_cases l : t<11*k+10
    · exact False.elim (clear (fun _ v => a.through e.2 (by omega)) g)
    by_cases q : t≤11*k+10
    · omega
    obtain ⟨_,u,v,w,_,d⟩ := g
    by_cases m : 11*k+19≤t
    · have h := a.separate e (by omega) v
      rw [show t-3+1=t-2 by omega,w] at h
      contradiction
    let j := t-11*k
    have z : 11≤j ∧ j<19 := by unfold j;omega
    have r : ∀ i : Fin 19,11≤i.val →
        (0x19df5:Nat).testBit (i.val-4)=true →
        (0x19df5:Nat).testBit (i.val-3)=true →
        (0x19df5:Nat).testBit (i.val-2)=true → i.val=14 := by decide +kernel
    rw [show t-4=11*k+(j-4) by unfold j;omega,a.after e (by omega)] at u
    rw [show t-3=11*k+(j-3) by unfold j;omega,a.after e (by omega)] at v
    rw [show t-2=11*k+(j-2) by unfold j;omega,a.after e (by omega)] at w
    have g : j=14 := r ⟨_,z.2⟩ z.1 u v w
    rw [show t=11*k+14 by unfold j at g;omega,a.after e (by decide)] at d
    contradiction
  rintro rfl
  refine ⟨by omega,?_,?_,?_,?_,(a.loss e).1⟩
  · rw [show 11*k+10-4=11*k+6 by omega,a.after e (by decide)]
    decide
  · rw [show 11*k+10-3=11*k+7 by omega,a.after e (by decide)]
    decide
  · rw [show 11*k+10-2=11*k+8 by omega,a.after e (by decide)]
    decide
  rw [show 11*k+10-1=11*k+9 by omega,a.after e (by decide)]
  decide

theorem Armed.exact_word (a : Armed x) :
    reports x t ↔ ∃ j,First (trial x) j ∧ t=11*j+10 := by
  constructor
  · intro g
    by_cases h : ∃ k,trial x k=true
    · obtain ⟨j,e⟩ := earliest h
      exact ⟨j,e,(a.word e).mp g⟩
    exact False.elim (clear (fun i u => a.through (k:=t+1)
      (fun r _ => Bool.eq_false_iff.mpr (fun q => h ⟨r,q⟩)) (by omega)) g)
  rintro ⟨j,e,w⟩
  exact (a.word e).mpr w

end Rule30.Quick.Stop.Free
