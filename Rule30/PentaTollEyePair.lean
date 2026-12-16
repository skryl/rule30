import Rule30.PentaTollEyeTrace

/-! A nonperiodic site forbids two adjacent ultimately periodic
sites anywhere to its east, even with different transients and
different periods. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false

def Cyclic (x : Row) (j : Int) (t p : Nat) := ∀k,t≤k → run x (k+p) j=run x k j

variable {x : Row} {j : Int} {t p : Nat}

theorem Cyclic.multiply (e : Cyclic x j t p) (n : Nat) : Cyclic x j t (p*n) := by
  induction n with
  | zero => intro k _;simp
  | succ n ih =>
    intro k l
    rw [Nat.mul_succ,←Nat.add_assoc,e _ (by omega),ih k l]

theorem Cyclic.back (a : Cyclic x j t p) (b : Cyclic x (j+1) t p) :
    Cyclic x (j-1) t p := by
  intro k l
  have h := a (k+1) (by omega)
  rw [show k+1+p=k+p+1 by omega,run,run,step,step,a k l,b k l] at h
  exact (show ∀v w m n,localRule v m n=localRule w m n → v=w by decide) _ _ _ _ h

theorem Cyclic.west (a : Cyclic x j t p) (b : Cyclic x (j+1) t p) (n : Nat) :
    Cyclic x (j-↑n) t p := by
  induction n generalizing j with
  | zero => simpa using a
  | succ n ih =>
    rw [show j-↑(n+1:Nat)=j-1-↑n by omega]
    exact ih (a.back b) (by rw [show j-1+1=j by omega];exact a)

theorem steady (e : ¬Changing x j) : ∃t p,0<p ∧ Cyclic x j t p := by
  apply Classical.byContradiction
  intro h
  apply e
  intro t p l
  apply Classical.byContradiction
  intro b
  exact h ⟨t,p,l,fun i a => Decidable.byContradiction (fun d => b ⟨i,a,d⟩)⟩

theorem Changing.pair {i : Int} (a : Changing x i) (l : i≤j) :
    Changing x j ∨ Changing x (j+1) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨t,p,u,c⟩ := steady (x:=x) (j:=j) (fun e => h (.inl e))
  obtain ⟨s,q,v,d⟩ := steady (x:=x) (j:=j+1) (fun e => h (.inr e))
  have b : Cyclic x j (t+s) (p*q) := fun k g => c.multiply q k (by omega)
  have f : Cyclic x (j+1) (t+s) (p*q) := by
    rw [Nat.mul_comm]
    exact fun k g => d.multiply p k (by omega)
  have z := b.west f (j-i).toNat
  rw [show j-↑(j-i).toNat=i by omega] at z
  obtain ⟨r,g,m⟩ := a (t+s) (p*q) (Nat.mul_pos u v)
  exact m (z r g)

end Rule30.Penta.Toll.Eye
