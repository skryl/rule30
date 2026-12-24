import Rule30.CouplerStripeSelectBankCascadeWords

/-! Within a fixed trigger phase the lower emitted word
identifies time modulo the matching rank interval. A change of any
stream negated by that interval has the same period. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t n u : Nat}

def Flips (x : Row) (s n : Nat) (f : Nat → Bool) :=
  ∀u,settledAt x s n≤u → f (u+interval n)=(!f u)

def delta (f : Nat → Bool) (u : Nat) := f u ^^ f (u+4)

theorem periods (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat) :
    issued x s (t+interval (n+1)*k) n=issued x s t n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,double n,←Nat.add_assoc,
      complement h (by omega),complement h (by omega),Bool.not_not,←double,ih]

theorem count (h : Loaded x s) (l : settledAt x s n≤t) (a : t≤u)
    (p : t%4=u%4) (e : ∀i,i<n → issued x s t i=issued x s u i) :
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

variable {f : Nat → Bool}

theorem cycle (d : Flips x s n f) (l : settledAt x s n≤t) (k : Nat) :
    delta f (t+interval n*k)=delta f t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,delta,
      show t+interval n*k+interval n+4=t+interval n*k+4+interval n by omega,
      d _ (by omega),d _ (by omega),←ih]
    exact (show ∀a b : Bool,((!a) ^^ !b)=(a ^^ b) by decide) _ _

theorem invariant (h : Loaded x s) (d : Flips x s n f) (l : settledAt x s n≤t)
    (b : settledAt x s n≤u) (p : t%4=u%4)
    (e : ∀i,i<n → issued x s t i=issued x s u i) : delta f t=delta f u := by
  rcases Nat.le_total t u with a|a
  · obtain ⟨k,rfl⟩ := count h l a p e
    exact (cycle d l k).symm
  obtain ⟨k,rfl⟩ := count h b a p.symm (fun i v => (e i v).symm)
  exact cycle d b k

end Rule30.WriteChain.Select.Bank.Cascade
