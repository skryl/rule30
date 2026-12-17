import Rule30.TrackFlagRecallBudget

/-! Every sample needed at t comes strictly after t/(log₂ t)^16.
In particular any observation start r with r² ≤ t suffices, even
if no record of the earlier orbit survives. -/
namespace Rule30.TrackPairRead.Recall
open TrackFlag.Walk (edge epoch within cycle exponent)
open TrackFlag.Walk.Feed (date)
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {p : CTS.Program} {t i r : Nat}

theorem scaling (p : CTS.Program) (a k : Nat) :
    edge p (a+k)=edge p a*(2^k)^16 := by
  unfold edge cycle exponent
  rw [←Nat.pow_mul,show 16*(a+k+1)=16*(a+1)+k*16 by omega,Nat.pow_add,Nat.mul_assoc]

theorem large (d : due p t) : 512≤t.log2 := by
  have g := d.1
  have l : 16≤(epoch p t).log2 := by unfold TrackFlag.Slate.enabled at g;omega
  have y : 2^16≤epoch p t := (Nat.le_log2 (TrackFlag.Slate.alive d.1)).mp l
  have k := duration d
  omega

theorem before (d : due p t) : t<edge p (base (epoch p t))*t.log2^16 := by
  have m := ((within p (epoch p t) t).mp rfl).2
  have h := large d
  have y : 2^(slot (epoch p t)+1)≤t.log2 := (Nat.le_log2 (by omega)).mp (windows d)
  have v := scaling p (base (epoch p t)) (slot (epoch p t)+1)
  rw [←Nat.add_assoc,index] at v
  rw [v] at m
  exact Nat.lt_of_lt_of_le m (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _))

theorem earliest (h : i∈visits p t) : edge p (base (epoch p t))≤i := by
  obtain ⟨_,j,m,_,l⟩ := found h
  have y := Fresh.later p m
  have f := (samples l).1
  have g := Solo.room p (base (epoch p t))
  omega

theorem recent (h : i∈visits p t) : t<i*t.log2^16 :=
  Nat.lt_of_lt_of_le (before (found h).1) (Nat.mul_le_mul_right _ (earliest h))

theorem exponential {k : Nat} (l : 9≤k) : (k+1)*32≤2^k := by
  induction l with
  | refl => decide
  | @step k h ih =>
    rw [Nat.pow_succ]
    omega

theorem power (d : due p t) : t.log2^16*t.log2^16≤t := by
  have u := large d
  have k : 9≤t.log2.log2 := (Nat.le_log2 (by omega)).mpr u
  have y := Nat.lt_log2_self (n:=t.log2)
  have l : t≠0 := by intro h;rw [h,Nat.log2_zero] at u;omega
  have v := Nat.le_trans (exponential k) (Nat.log2_self_le (by omega : t.log2≠0))
  rw [←Nat.pow_add]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt y) _)
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : (2:Nat)>0) v) (Nat.log2_self_le l)

theorem quadratic (d : due p t) (h : r*r≤t) : r*t.log2^16≤t := by
  by_cases k : r≤t.log2^16
  · exact Nat.le_trans (Nat.mul_le_mul_right _ k) (power d)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge k)) h

theorem restored (h : r*r≤t) (g : i∈visits p t) : r<i := by
  by_cases y : i≤r
  · have m := Nat.le_trans (Nat.mul_le_mul_right _ y) (quadratic (found g).1 h)
    exact False.elim (Nat.not_lt.mpr m (recent g))
  omega

end Rule30.TrackPairRead.Recall
