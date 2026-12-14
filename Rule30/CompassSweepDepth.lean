import Rule30.CompassSweepMass

/-!
Every orbit has commands with arbitrarily many promotions. After
the mismatch count grows, every sufficiently high fresh write has
this property. The read of its output at the next lower address
will also have to cross many stages.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep

theorem monotone (n m : Nat) : mass n≤mass (label n m) := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [succ]
    have := nondecreasing (label n m)
    omega

theorem grows (n k : Nat) : ∃ m, k≤m ∧ k≤mass (label n m) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m,u,v⟩ := ih
    obtain ⟨a,e⟩ := first (label n m)
    have h := nondecreasing (label (label n m) a)
    rw [decide_eq_true e,show true.toNat=1 by rfl] at h
    have z := monotone (label n m) a
    exact ⟨m+a+1,by omega,by rw [succ,plus];omega⟩

theorem near {n : Nat} (h : blank n (target n+2)) : mass n≤2*depth n+4 := by
  have a := estimate n (target n)
  rw [measured h,count,count,depth]
  have u (v : Bool) : v.toNat≤1 := by cases v <;> decide
  have := u (mismatch n (target n+1))
  have := u (mismatch n (target n))
  have := u (!n.testBit (target n))
  have := u (!n.testBit (target n+1))
  omega

theorem high (n limit : Nat) :
    ∃ a, limit<a ∧ ∀ k, (label n a).log2<k → ∃ m, a≤m ∧
      blank (label n m) k ∧ target (label n m)=k ∧ limit<depth (label n m) ∧
      2*limit+4<mass (label n m) := by
  obtain ⟨a,u,v⟩ := grows n (2*limit+5)
  refine ⟨a,by omega,?_⟩
  intro k h
  have p : blank (label n a) k := fun i hi => Watched.short _ _ (by omega)
  obtain ⟨r,z,e⟩ := fresh p
  have t := monotone (label n a) r
  have d := cost (n:=label (label n a) r) (by rw [e];exact z)
  refine ⟨a+r,by omega,?_⟩
  rw [plus]
  exact ⟨z,e,by omega,by omega⟩

theorem unbounded (n limit : Nat) :
    ∃ a k, limit<a ∧ limit<k ∧ blank (label n a) (k+1) ∧
      target (label n a)=k+1 ∧ limit<depth (label n a) ∧
      2*limit+4<mass (label n a) := by
  obtain ⟨t,h,u⟩ := high n limit
  let k := (label n t).log2+limit+1
  obtain ⟨a,v,z⟩ := u (k+1) (by unfold k;omega)
  exact ⟨a,k,by omega,by unfold k;omega,z⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep
