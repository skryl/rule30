import Rule30.CompassTurnArm

/-!
Some command boundaries cannot be skipped once their preceding
block has begun. These boundaries give recurring unbounded examples
of both branches on a single trajectory.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (index)

def Hit (a b : Nat) := ∃ t, iterateSource step a t=b

theorem combine (n t u : Nat) :
    iterateSource step n (t+u)=iterateSource step (iterateSource step n t) u := by
  induction t generalizing n with
  | zero => simp [iterateSource]
  | succ t ih => rw [Nat.succ_add,iterateSource,ih];rfl

theorem Hit.thenHit {a b c : Nat} (h : Hit a b) (g : Hit b c) : Hit a c := by
  obtain ⟨t,e⟩ := h
  obtain ⟨u,f⟩ := g
  exact ⟨t+u,by rw [combine,e,f]⟩

theorem once (n : Nat) : Hit n (step n) := ⟨1,rfl⟩

theorem cannot {n i m : Nat} (p : m%4≠0)
    (lo : 2^i*m<n+1) (hi : n+1<2^i*(m+1)) :
    step n<2^i*(m+1) := by
  let j := index n
  by_cases s : branch n j=false
  · rw [step,show index n=j from rfl,s]
    exact hi
  have sb : branch n j=true := by simpa using s
  let k := n/2^(j+1)
  have v : k%4=0 := of_decide_eq_true sb
  have e : n+1=2^j*(2*k+1) := starts rfl
  have low : j<i := by
    by_cases c : i≤j
    · obtain ⟨q,a⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 c) (show 2^j ∣ n+1 from ⟨_,e⟩)
      rw [a] at lo hi
      have := Nat.lt_of_mul_lt_mul_left lo
      have := Nat.lt_of_mul_lt_mul_left hi
      omega
    omega
  have u := Nat.two_pow_pos j
  have d : step n=2^j*(2*k+3) := by
    rw [step,trial,show index n=j from rfl,sb,e,
      Nat.pow_succ,show 2*k+3=2*k+1+2 by omega,Nat.mul_add (2^j) (2*k+1)]
    simp
  by_cases g : step n<2^i*(m+1)
  · exact g
  obtain ⟨q,r⟩ := Nat.pow_dvd_pow 2 (show j+1≤i by omega)
  have b : 2^i*(m+1)=2^j*(2*(q*(m+1))) := by rw [r,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  rw [b,e] at hi
  rw [b,d] at g
  have a := Nat.lt_of_mul_lt_mul_left hi
  have f := Nat.le_of_mul_le_mul_left (Nat.le_of_not_lt g) u
  have r1 : q*(m+1)=k+1 := by omega
  by_cases h : i=j+1
  · rw [h] at r
    have : q=1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (by rw [←r,Nat.mul_one])
    rw [this,Nat.one_mul] at r1
    omega
  obtain ⟨t,z⟩ := Nat.pow_dvd_pow 2 (show j+1+1≤i by omega)
  rw [z,Nat.pow_succ,Nat.mul_assoc] at r
  have a := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) r
  rw [←a,Nat.mul_assoc] at r1
  omega

theorem attain {i m n : Nat} (p : m%4≠0)
    (lo : 2^i*m≤n) (hi : n<2^i*(m+1)) :
    Hit n (2^i*(m+1)-1) := by
  by_cases e : n+1=2^i*(m+1)
  · exact ⟨0,by rw [←e,Nat.add_sub_cancel];rfl⟩
  have u := progress n
  have v := cannot p (show 2^i*m<n+1 by omega) (show n+1<2^i*(m+1) by omega)
  exact (once n).thenHit (attain p (by omega) v)
termination_by 2^i*(m+1)-n
decreasing_by omega

end Rule30.Rotor.Front.Pair.Compass.Turn
