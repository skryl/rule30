import Rule30.QueueVetoFuseTrackVelocityPass

/-! A counter with two classes. In the second class the first
twelve hits may always be ignored. This allows the total counter to
stay unchanged at the single permitted change of class. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

def Permit (x : Meter) (k : Nat) (d : Int) :=
  k≤x.skip+x.width ∧
    (k≤x.skip ∨ ↑x.post<d ∨
      (-↑x.pre≤d ∧ d≤↑x.post ∧ x.bits.testBit (site (k-x.skip-1) d)=true))

variable {x y : Meter} {k D : Nat} {d e : Int}

theorem start (s : Safe y) (u : k≤y.skip) (e : Int) :
    Permit y (addHit k e) e := by
  have v : 0<y.width := by unfold Meter.width;split <;> decide
  by_cases z : e=0
  · rw [z,addHit,if_pos rfl]
    refine ⟨by omega,.inr (.inr ⟨by omega,by omega,?_⟩)⟩
    rw [show k+1-y.skip-1=0 by omega]
    exact s.2.2.1
  exact ⟨by unfold addHit;split <;> omega,.inl (by rwa [addHit,if_neg z])⟩

theorem enter (r : Follows y x D) (sx : Safe x) (sy : Safe y)
    (h : Permit x k d) (b : x.slow=y.slow → d+↑(inc x D)=e+↑(dec x D)) :
    Permit y (addHit k e) e := by
  unfold Follows at r
  by_cases a : x.slow=y.slow
  · rw [if_pos a] at r
    have z := b a
    have g : x.skip=y.skip := by rw [Meter.skip,Meter.skip,a]
    have w : x.width=y.width := by rw [Meter.width,Meter.width,a]
    by_cases v : k≤x.skip
    · exact start sy (by omega) e
    obtain ⟨l,h⟩ := h
    rcases h with f | f | ⟨f,j,t⟩
    · omega
    · have m : ↑y.post<e := by have := r.2.1;omega
      rw [addHit,if_neg (by omega : e≠0)]
      exact ⟨by omega,.inr (.inl m)⟩
    have i : -↑y.pre≤e := by have := r.1;omega
    by_cases o : ↑y.post<e
    · rw [addHit,if_neg (by omega : e≠0)]
      exact ⟨by omega,.inr (.inl o)⟩
    have m : -38≤e := by have := sy.2.1;omega
    have n : -38≤d := by have := sx.2.1;omega
    have p : e≤38 := by have := sy.1;omega
    have t' := shiftBit t z n m
    have le : x.width≤12 := by unfold Meter.width;split <;> decide
    have f' := copyBit r.2.2 (passBit (y:=y) t' (by omega) m p (by omega))
    have h' := within sy f'
    have j' : addHit (k-x.skip-1) e=addHit k e-y.skip-1 := by
      unfold addHit
      split <;> omega
    rw [j'] at f' h'
    exact ⟨by omega,.inr (.inr ⟨i,by omega,f'⟩)⟩
  rw [if_neg a] at r
  apply start sy
  have m := h.1
  have u : y.slow=true := by cases f : y.slow <;> simp_all
  rw [Meter.skip,Meter.width,r] at m
  rw [Meter.skip,u]
  simp only [Bool.false_eq_true,if_false,if_true] at m ⊢
  omega

theorem Permit.bound (h : Permit x k d) : k≤20 := by
  have l := h.1
  unfold Meter.skip Meter.width at l
  split at l <;> omega

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
