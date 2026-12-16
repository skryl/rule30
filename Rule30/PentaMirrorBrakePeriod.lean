import Rule30.PentaMirrorBrakeRing

/-! Exact period verification. Only one bit is needed for each
of the five proper maximal divisors of 78474. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


open Packet

theorem multiple {a b : Nat} (e : run seed a=seed) (g : a∣b) : run seed b=seed := by
  obtain ⟨k,rfl⟩ := g
  induction k with
  | zero => rw [Nat.mul_zero,run]
  | succ k ih => rw [Nat.mul_succ,run_add,ih,e]

theorem remainder {a : Nat} (e : run seed a=seed) (b : Nat) :
    run seed (b%a)=run seed b := by
  conv => rhs; rw [←Nat.div_add_mod b a,run_add,multiple e ⟨_,rfl⟩]

theorem common {a b : Nat} (e : run seed a=seed) (f : run seed b=seed) :
    run seed (Nat.gcd a b)=seed := by
  induction a,b using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left,f]
  | H1 m n l ih => rw [Nat.gcd_rec];exact ih ((remainder e n).trans f) e

theorem proper {j : Nat} (a : j<78474) (b : j∣78474) :
    j∣39237 ∨ j∣26158 ∨ j∣7134 ∨ j∣2706 ∨ j∣1914 := by
  by_cases e : j≤280
  · have table : ∀i : Fin 281,i.val∣78474 →
        i.val∣39237 ∨ i.val∣26158 ∨ i.val∣7134 ∨ i.val∣2706 ∨ i.val∣1914 := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      decide +kernel
    exact table ⟨j,by omega⟩ b
  obtain ⟨u,g⟩ := b
  have r : 1<u := by
    by_cases d : u=0
    · rw [d,Nat.mul_zero] at g;omega
    by_cases d : u=1
    · rw [d,Nat.mul_one] at g;omega
    omega
  have l : u≤280 := by
    have d := Nat.mul_le_mul (show 281≤j by omega) (Nat.le_refl u)
    omega
  have table : ∀i : Fin 281,1<i.val → i.val∣78474 →
        78474/i.val∣39237 ∨ 78474/i.val∣26158 ∨ 78474/i.val∣7134 ∨
          78474/i.val∣2706 ∨ 78474/i.val∣1914 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    decide +kernel
  have y := table ⟨u,by omega⟩ r ⟨j,g.trans (Nat.mul_comm _ _)⟩
  rwa [Nat.div_eq_of_eq_mul_left (by omega : 0<u) g] at y

theorem changed (q r i a : Nat) (l : r≤2706) (b : a<29)
    (v : ((i:Int)+18*q)%29=a)
    (d : (evolve window r).testBit (2784-r+a)≠seed i) : run seed (2706*q+r)≠seed := by
  intro h
  have e := congrFun h i
  rw [spinning,residue _ (show ((i:Int)+18*q)%29=a%29 by omega),short r l a b] at e
  exact d e

set_option maxHeartbeats 5000000 in
theorem minimal {j : Nat} (h : 0<j) (v : j<78474) : run seed j≠seed := by
  intro e
  have f := common e period
  rcases proper (Nat.lt_of_le_of_lt (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)) v)
      (Nat.gcd_dvd_right _ _) with b|b|b|b|b
  · exact changed 14 1353 1 21 (by decide) (by decide) (by decide)
      (by decide +kernel) (multiple f b)
  · exact changed 9 1804 0 17 (by decide) (by decide) (by decide)
      (by decide +kernel) (multiple f b)
  · exact changed 2 1722 0 7 (by decide) (by decide) (by decide)
      (by decide +kernel) (multiple f b)
  · exact changed 1 0 1 19 (by decide) (by decide) (by decide)
      (by decide +kernel) (multiple f b)
  exact changed 0 1914 7 7 (by decide) (by decide) (by decide)
      (by decide +kernel) (multiple f b)

theorem distinct {u v : Nat} (a : u<v) (b : v<u+78474) :
    run seed u≠run seed v := by
  intro h
  let n := (u+1)*78474
  let t := n-u
  have m : run seed n=seed := multiple period ⟨u+1,Nat.mul_comm _ _⟩
  have r : run seed (u+t)=run seed (v+t) := by rw [run_add,h,run_add]
  rw [show u+t=n by unfold n t;omega,show v+t=n+(v-u) by unfold n t;omega,
    run_add,m] at r
  exact minimal (by omega : 0<v-u) (by omega) r.symm

end Rule30.Penta.Mirror.Brake
