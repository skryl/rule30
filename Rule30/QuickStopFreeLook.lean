import Rule30.QuickStopFreeLookRow

/-! After three returns, two pairs of high and low readings
and one further high predict a launch on the next cycle.
Site 25 predicts which of the two possible operands will launch. -/
namespace Rule30.Quick.Stop.Free.Port.Look

variable {x : Row} {k i z : Nat}

private theorem earlier (a : Primed x) (p : ∀ j<k,issued x j=false) (l : i<k)
    (h : z.testBit (index (run x (11*(i+1))))=true) :
    (miss z).testBit (index (run x (11*i)))=true := by
  have e := p i l
  simp only [issued,choice,decide_eq_false_iff_not] at e
  apply cycle (a.visit (fun j w => p _ (by omega))) (Classical.byContradiction e)
  rwa [←run_add,←Nat.mul_succ]

private theorem gone (a : Primed x) (p : ∀ j<k,issued x j=false) (l : 3≤k)
    (h : z.testBit (index (run x (11*k)))=true) : miss (miss (miss z))≠0 := by
  have u := earlier a p (i:=k-1) (by omega) (z:=z) (by rw [show k-1+1=k by omega];exact h)
  have v := earlier a p (i:=k-2) (by omega) (z:=miss z)
    (by rw [show k-2+1=k-1 by omega];exact u)
  have w := earlier a p (i:=k-3) (by omega) (z:=miss (miss z))
    (by rw [show k-3+1=k-2 by omega];exact v)
  intro e
  rw [e,Nat.zero_testBit] at w
  contradiction

theorem accurate (a : Primed x) (p : ∀ j<k+1,issued x j=false) (l : 3≤k) :
    prediction (run x (11*k))=result (run x (11*(k+1))) := by
  generalize h : result (run x (11*(k+1)))=c
  have v : Case c := by
    rw [←h,result]
    split
    · exact Or.inl rfl
    rcases Map.Wave.classify a p (by omega) with g|g
    · have q : choice x (k+1)≠0 := by assumption
      exact False.elim (q g.2)
    exact Or.inr g.1
  apply Classical.byContradiction
  intro b
  have u := earlier a p (k:=k+1) (i:=k) (by omega) (terminal v h)
  apply gone a (k:=k) (fun j s => p _ (by omega)) l (z:=bad c) _ (blocked v)
  rw [bad,Nat.testBit_and,u,wrong_bit v b]
  decide

theorem now (a : Primed x) (p : ∀ j<k,issued x j=false) (l : 3≤k)
    (g : sign (run x (11*k))=true) : issued x k=false := by
  let y := run x (11*k)
  have v : (operand y).testBit 3=true ∧ (operand y).testBit 6=false := by
    rw [Port.bit _ (by decide),Port.bit _ (by decide)]
    simp [sign] at g
    exact ⟨g.1.1.1.2,g.1.1.2⟩
  rcases Map.Wave.classify a p l with h|h
  · rw [issued,h.2];decide
  have q : operand y=39 ∨ operand y=125 := h.1
  rcases q with e|e <;> rw [e] at v <;> exact False.elim ((by decide : ¬_) v)

theorem next (a : Primed x) (p : ∀ j<k,issued x j=false) (l : 3≤k) :
    sign (run x (11*k))=true ↔ First (issued x) (k+1) := by
  constructor
  · intro g
    have u := now a p l g
    have v (j : Nat) (w : j<k+1) : issued x j=false := by
      by_cases b : j=k
      · rw [b];exact u
      exact p _ (by omega)
    refine ⟨?_,v⟩
    apply decide_eq_true
    intro h
    have m := accurate a v l
    unfold choice at h
    rw [prediction,g,result,if_pos h,if_pos rfl] at m
    split at m <;> omega
  intro g
  have h := accurate a g.2 l
  have w := launch g
  unfold choice at w
  rw [result,if_neg w] at h
  rcases Map.Wave.classify a g.2 (by omega) with u|u
  · exact False.elim (launch g u.2)
  cases e : sign (run x (11*k))
  · rw [prediction,e,if_neg (by decide)] at h
    have q : Map.Wave.value x (k+1)=0 := h.symm
    rcases u.1 with y|y <;> omega
  rfl

end Rule30.Quick.Stop.Free.Port.Look
