import Rule30.DoubleRelayBobbinTrackPostPureRolling

/-! A common finite menu may change the hop duration at every round.
Two inputs with opposite eventual Penta answers cannot share that
choice of durations even if all their other appointments differ. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
set_option Elab.async false

variable {x y : Row} {b c : Bool}

def Together (N : Nat) (x y : Row) (b c : Bool) :=
  ∀M,∃ n<N,∃ t k s l,M≤t ∧ t+M≤period n*k ∧ M≤s ∧ s+M≤period n*l ∧
    Band n x t k b ∧ Band n y s l c

theorem recur {N : Nat} (g : Together N x y b c) :
    ∃n<N, Deep n x b ∧ Deep n y c := by
  induction N with
  | zero => obtain ⟨_,l,_⟩ := g 0;omega
  | succ N ih =>
    by_cases u : ∀M, ∃t k s l,M≤t ∧ t+M≤period N*k ∧ M≤s ∧ s+M≤period N*l ∧
        Band N x t k b ∧ Band N y s l c
    · refine ⟨N,by omega,?_,?_⟩
      · intro M
        obtain ⟨t,k,_,_,m,l,_,_,f,_⟩ := u M
        exact ⟨t,k,m,l,f⟩
      intro M
      obtain ⟨_,_,s,l,_,_,m,r,_,f⟩ := u M
      exact ⟨s,l,m,r,f⟩
    obtain ⟨j,z⟩ := Classical.not_forall.mp u
    have q : Together N x y b c := by
      intro M
      obtain ⟨n,e,t,k,s,l,p,a,r,h,w,v⟩ := g (M+j)
      have l' : n≠N := by
        rintro rfl
        exact z ⟨t,k,s,l,by omega,by omega,by omega,by omega,w,v⟩
      exact ⟨n,by omega,t,k,s,l,by omega,by omega,by omega,by omega,w,v⟩
    obtain ⟨n,a,e⟩ := ih q
    exact ⟨n,by omega,e⟩

theorem menu (a : Tail x) (s : Tail y) {N : Nat} (g : Together N x y b c) : b=c := by
  obtain ⟨_,_,u,v⟩ := recur g
  exact constant a s u v

def Across (N : Nat) (x y : Row) (p q : CTS.Program) (v w : Nat) :=
  ∀M,∃ n<N,∃ i j t k s l, M≤i ∧ M≤j ∧ M≤t ∧ t+M≤period n*k ∧ M≤s ∧ s+M≤period n*l ∧
    Band n x t k (Penta.Pulse.read p Two.CM.example3 ⟨0,0,v⟩ i) ∧
    Band n y s l (Penta.Pulse.read q Two.CM.example3 ⟨0,1,w⟩ j)

theorem changing {N : Nat} {p q : CTS.Program} {v w : Nat} (a : Tail x) (s : Tail y) :
    ¬Across N x y p q v w := by
  intro g
  obtain ⟨m,f⟩ := (Penta.Pulse.observe_permanent q Two.CM.example3 ⟨0,1,w⟩).mpr
    ((Two.CM.example3_result 1 w).mpr (by decide))
  have h : Together N x y false true := by
    intro M
    obtain ⟨n,z,i,j,t,k,u,l,_,e,b,r,c,d,y₀,y₁⟩ := g (m+M)
    have low : Penta.Pulse.read p Two.CM.example3 ⟨0,0,v⟩ i=false := by
      apply Bool.eq_false_iff.mpr
      intro k
      have := (Two.CM.example3_result 0 v).mp
        ((Penta.Pulse.observe p Two.CM.example3 ⟨0,0,v⟩).mp ⟨i,k⟩)
      omega
    rw [low] at y₀
    rw [f j (by omega)] at y₁
    exact ⟨n,z,t,k,u,l,by omega,by omega,by omega,by omega,y₀,y₁⟩
  exact Bool.false_ne_true (menu a s h)

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
