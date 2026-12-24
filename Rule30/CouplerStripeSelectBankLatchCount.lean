import Rule30.CouplerStripeSelectBankLatchWord

/-! At a common clock phase, the lower local registers
identify time modulo the action period. Thus the instantaneous
action depends on these logical bits alone. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Cascade (index settledAt double)
attribute [local irreducible] Carrier.ray index

variable {x : Row} {s t n u : Nat}

theorem periods (h : Installed x s) (l : settledAt x s n≤t) (k : Nat) :
    stored x s (t+interval (n+1)*k) n=stored x s t n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,double n,←Nat.add_assoc,
      complement h (by omega),complement h (by omega),Bool.not_not,←double,ih]

theorem count (h : Installed x s) (l : settledAt x s n≤t) (a : t≤u)
    (p : t%4=u%4) (e : ∀i,i<n → stored x s t i=stored x s u i) :
    ∃k,u=t+interval n*k := by
  induction n with
  | zero =>
    refine ⟨u/4-t/4,?_⟩
    rw [show interval 0=4 by rfl]
    omega
  | succ n ih =>
    have b := enough h l (Nat.le_succ n)
    obtain ⟨q,g⟩ := ih b (fun i v => e i (by omega))
    obtain ⟨k,d⟩ : ∃k : Nat,q=k+k ∨ q=k+k+1 := ⟨q/2,by omega⟩
    rcases d with d|d
    · exact ⟨k,by rw [g,d,double,Nat.mul_add,Nat.add_mul]⟩
    have w := e n (by omega)
    rw [g,d,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.add_mul,←double,←Nat.add_assoc,
      complement h (by omega),periods h b] at w
    exact False.elim ((show ∀r : Bool,r≠(!r) by decide) _ w)

theorem invariant (h : Installed x s) (l : settledAt x s n≤t)
    (b : settledAt x s n≤u) (p : t%4=u%4)
    (e : ∀i,i<n → stored x s t i=stored x s u i) :
    action x (index x s n) t=action x (index x s n) u := by
  rcases Nat.le_total t u with a|a
  · obtain ⟨k,rfl⟩ := count h l a p e
    exact (again (live h n) l k).symm
  obtain ⟨k,rfl⟩ := count h b a p.symm (fun i v => (e i v).symm)
  exact again (live h n) b k

end Rule30.WriteChain.Select.Bank.Latch
