import Rule30.CouplerStripeSelectBankVoteRiseTruth

/-! In every active case one further literal bit
reverses the next physical timing choice. The two earlier
answers and the address remain the same. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {k t m : Nat} {a b p q : Bool}

theorem side (g : Depth.Gap (right x t) (k+1) b) : primary x t k=b := by
  cases b
  · exact g.clear _ (by simp [Depth.spot,Depth.slot];omega) (Flow.negative _)
  rw [primary,show Depth.slot k=Depth.spot (k+1) true by simp [Depth.spot,Depth.slot];omega]
  exact g.mark

theorem active (h : Supports m k a p q) (v w : Bool) (u : combine v w p q=true) :
    ∃x y b,Case x m k a p q v w false (k+1) b ∧
      Case y m k a p q v w true (k+1) b ∧
      (∀i : Int,i≠Depth.slot k-2 → x i=y i) ∧
      (Fork.nextWait x (pulse (m+1)) (k+1) b=0 ↔
        Fork.nextWait y (pulse (m+1)) (k+1) b≠0) := by
  obtain ⟨x,j,b,f⟩ := truth h v w false
  obtain ⟨y,r,c,g⟩ := truth h v w true
  obtain ⟨l,_⟩ := f.active u
  obtain ⟨e,_⟩ := g.active u
  subst j
  subst r
  have d := f.firstOutput.trans g.firstOutput.symm
  have z := f.secondOutput.trans g.secondOutput.symm
  have s := agree f.patch g.patch
  have w := ((transmitted s _ (pulse (m+1)) _).mp ⟨d,z⟩).1
  rw [side f.branch.next.scan.address,side g.branch.next.scan.address] at w
  subst c
  have q' : target x (pulse (m+1)) k≠target y (pulse (m+1)) k := by
    rw [f.third,g.third]
    decide
  refine ⟨x,y,b,f,g,?_,wait f.patch g.patch d z q' b⟩
  intro i l
  by_cases b : Depth.slot k-1≤i
  · exact prefixOf s d z _ b
  have j : i≤Flow.site (Depth.slot k) 3 := by unfold Flow.site;omega
  exact (f.patch i (Or.inl j)).trans (g.patch i (Or.inl j)).symm

end Rule30.WriteChain.Select.Bank.Vote.Rise
