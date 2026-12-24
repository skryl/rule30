import Rule30.CouplerStripeSelectBankCheck

/-! Cover all three writes in a cycle. The two compared
states have opposite drives. After a half-cycle they exchange. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem traverse (n : Fin 3) (v : Nat → Frame) (b : Nat → Bool)
    (e : ∀t,v (t+1)=turn (v t) (b t))
    (k : Nat) (h : ∀t,t<2*(k+1) → miss n (v t) (b t)=true) :
    allowed n (v 0) (v (2*(k+1)))=true := by
  induction k with
  | zero =>
    rw [show 2*(0+1)=0+1+1 by decide,e,e]
    exact checked _ _ _ _ _ (.inl rfl) (h 0 (by decide))
      (by rw [←e];exact h 1 (by decide))
  | succ k ih =>
    have a := ih (fun _ l => h _ (by omega))
    rw [show 2*(k+1+1)=2*(k+1)+1+1 by omega,e,e]
    exact checked _ _ _ _ _ (.inr a) (h _ (by omega))
      (by rw [←e];exact h _ (by omega))

theorem witness (n : Fin 3) (v : Nat → Frame) (b : Nat → Bool)
    (e : ∀t,v (t+1)=turn (v t) (b t))
    (P : Nat) (l : 0<P) (p : P%2=0) (w : v P=((v 0).2,(v 0).1)) :
    ∃t,t<P ∧ (matchOne n (v t).1 (b t)=true ∨ matchOne n (v t).2 (!b t)=true) := by
  apply Classical.byContradiction
  intro bad
  have h (t : Nat) (u : t<P) : miss n (v t) (b t)=true := by
    have d : ¬(matchOne n (v t).1 (b t)=true ∨ matchOne n (v t).2 (!b t)=true) :=
      fun y => bad ⟨t,u,y⟩
    simpa [miss] using d
  have z := traverse n v b e (P/2-1) (fun t u => h t (by omega))
  rw [show 2*(P/2-1+1)=P by omega,w,noSwap] at z
  contradiction

theorem occurs (n : Fin 3) (z : Nat → Pair) (b : Nat → Bool)
    (e : ∀t,z (t+1)=step (z t) (b t))
    (P : Nat) (l : 0<P) (p : P%2=0) (w : z (2*P)=z 0)
    (g : ∀t,b (t+P)=(!b t)) :
    ∃t,t<2*P ∧ b t=(want n).1 ∧ z t=(false,(want n).2) := by
  let v := fun t => (z t,z (t+P))
  have q (t : Nat) : v (t+1)=turn (v t) (b t) := by
    simp only [v,turn,show t+1+P=t+P+1 by omega,e,g]
  have u : v P=((v 0).2,(v 0).1) := by
    simp only [v,Nat.zero_add,show P+P=2*P by omega,w]
  obtain ⟨t,a,y⟩ := witness n v b q P l p u
  have m (i : Nat) (r : matchOne n (z i) (b i)=true) :
      b i=(want n).1 ∧ z i=(false,(want n).2) := by
    simp [matchOne] at r
    exact ⟨r.1.1,Prod.ext r.1.2 r.2⟩
  rcases y with f|f
  · exact ⟨t,by omega,m t f⟩
  exact ⟨t+P,by omega,m (t+P) (by rw [g];exact f)⟩

end Rule30.WriteChain.Select.Bank
