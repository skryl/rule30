import Rule30.CompassGrowthCounterScaleCut

/-!
The stopping variant returns through arbitrarily many distinct
mass levels. The stopping round is the 2-adic valuation of X+Y+1.
This identity is proved after constructing the orbit. It is not
used by the seed or the observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Stop (odd)

theorem decompose {n : Nat} (h : 0<n) : ∃ d u, n=2^d*u ∧ odd u=true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n%2=1
    · exact ⟨0,n,by simp,decide_eq_true a⟩
    obtain ⟨d,u,e,g⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨d+1,u,?_,g⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc,←e];omega

theorem forward_shift (n j : Nat) : series n (j+1)=series (grow n) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [series,ih];rfl

theorem valuation (d u : Nat) (b : odd u=true) :
    (∀ k<d, odd (series (2^d*u) k)=false) ∧
      odd (series (2^d*u) d)=true ∧ series (2^d*u) d=3^d*u := by
  induction d generalizing u with
  | zero => simp [series,b]
  | succ d ih =>
    have a : 2^(d+1)*u=2*(2^d*u) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    have e : grow (2^(d+1)*u)=2^d*(3*u) := by
      have r := rounded (2^(d+1)*u)
      rw [a] at r
      rw [a,Nat.mul_left_comm _ 3]
      omega
    have p : odd (3*u)=true := by
      have := of_decide_eq_true b
      exact decide_eq_true (by omega)
    obtain ⟨g,h,v⟩ := ih _ p
    refine ⟨?_,by rw [forward_shift,e,h],?_⟩
    · intro k hk
      cases k with
      | zero => rw [series,a];exact decide_eq_false (by omega)
      | succ k => rw [forward_shift,e];exact g k (by omega)
    rw [forward_shift,e,v,Nat.pow_succ,Nat.mul_assoc]

theorem stops (x y d u : Nat) (e : x+y+1=2^d*u) (b : odd u=true) :
    let i := count x y d
    let m := 3^d*u
    d≤i ∧
    (∀ k≤i, ¬Two.stopped (program true) (config true x y k)) ∧
    (∀ k<i, signal x y k≠.copy true) ∧ signal x y i=.copy true ∧
    config true x y (i+1)=⟨.stop,0,3*m/2⟩ := by
  obtain ⟨g,h,v⟩ := valuation d u b
  have a : ∀ k<d, odd (amount x y k)=false := by unfold amount;rw [e];exact g
  have p : odd (amount x y d)=true := by unfold amount;rw [e];exact h
  have f := first_cut x y d a p
  have j : amount x y d=3^d*u := by unfold amount;rw [e,v]
  have l (k : Nat) : k≤count x y k := by
    induction k with
    | zero => omega
    | succ k ih => have := visits_later x y k;omega
  dsimp only
  rw [←j]
  exact ⟨l _,fun k hk => (f.1 k hk).2,f.2.1,f.2.2.1,f.2.2.2.2.1⟩

theorem arbitrarily_late (d : Nat) :
    ∃ x y i, d≤i ∧ (∀ k≤i, ¬Two.stopped (program true) (config true x y k)) ∧
      (∀ k<i, signal x y k≠.copy true) ∧ signal x y i=.copy true ∧
      Two.stopped (program true) (config true x y (i+1)) := by
  let x := 2^d-1
  have p : 0<2^d := Nat.pow_pos (by decide)
  have e : x+0+1=2^d*1 := by unfold x;omega
  obtain ⟨h,g,f,b,a⟩ := stops x 0 d 1 e rfl
  exact ⟨x,0,_,h,g,f,b,by rw [a];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
