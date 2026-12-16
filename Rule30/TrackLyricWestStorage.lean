import Rule30.TrackLyricWestBound
import Rule30.TrackLyricWestCM2

/-! The register value is at most linear in the bit length of
elapsed time. For a fixed program the number of stored bits is
O(log log(t+4)), even for an arbitrary incoming bit stream. -/
namespace Rule30.TrackLyric.West.Slots
set_option Elab.async false
set_option maxHeartbeats 1050000
set_option maxRecDepth 1000

theorem startSize (p : CTS.Program) (n : Nat) (live : Bool) :
    exponent p n 0 (stage live)≤16*block p*((n+1)*(n+1))+4 := by
  have a : 2^((n+1).log2+1)≤2*(n+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.le_log2 (by omega)).mp (Nat.le_refl _))
  have b := Nat.mul_le_mul_left (block p) a
  rw [Nat.mul_left_comm (block p) 2] at b
  have c := Nat.mul_le_mul_right (n+1) b
  rw [Nat.mul_assoc 2,Nat.mul_assoc (block p) (n+1)] at c
  have d : stage live≤4 := by cases live <;> decide
  rw [exponent,slot,base,span,Nat.mul_assoc 16]
  omega

theorem startBound (p : CTS.Program) (n E : Nat) (live : Bool)
    (a : n+1≤factor p*(label p (E/8)+1)) :
    exponent p n 0 (stage live)≤gain p*(E+1) := by
  apply Nat.le_trans (startSize ..)
  have h := Nat.mul_le_mul a a
  rw [Nat.mul_mul_mul_comm] at h
  have b := Nat.le_trans h
    (Nat.mul_le_mul_left _ (Nat.le_trans (halfWidth p (E/8)) (by omega : E/8+1≤E+1)))
  have c := Nat.mul_le_mul_left (16*block p) b
  rw [gain,Nat.add_mul (16*block p*(factor p*factor p)) 8 (E+1),Nat.mul_assoc (16*block p) (factor p*factor p)]
  omega

theorem turned (p : CTS.Program) (E : Nat) (b : Bool) : turn p E b≤gain p*(E+1) := by
  have m : 8*(E+1)≤gain p*(E+1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  unfold turn;dsimp only
  split
  · have : b.toNat≤1 := by cases b <;> decide
    omega
  split
  · exact startBound _ _ _ _ (progressBound ..)
  split
  · exact startBound _ _ _ _ (surveyBound ..)
  omega

theorem storage (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    register p f t≤1024*period p+gain p*(epoch p t+1) := by
  induction t with
  | zero => rw [initialized];exact Nat.le_add_right ..
  | succ t ih =>
    have m : epoch p t≤epoch p (t+1) :=
      Nat.le_of_not_gt fun a => Nat.not_lt_of_le (Nat.le_succ _) (later a)
    rw [register,update]
    split
    · rename_i a
      have b := (Bool.and_eq_true _ _).mp a
      have c := (Bool.and_eq_true _ _).mp (show due p (register p f t) t=true from b.1)
      have d : register p f t≤epoch p t := of_decide_eq_true c.1
      exact Nat.le_trans (turned ..) (Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_trans d m))) (Nat.le_add_left ..))
    exact Nat.le_trans ih (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ m)) _)

theorem logBound (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    register p f t≤1024*period p+gain p*(t.log2+1) := by
  apply Nat.le_trans (storage ..)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.succ_le_succ
  unfold epoch
  by_cases e : t/period p=0
  · exact Nat.le_trans (Nat.log2_le_self _) (by rw [e];exact Nat.zero_le _)
  have y := Nat.div_le_self t (period p)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero e) y))).mpr
    (Nat.le_trans ((Nat.le_log2 e).mp (Nat.le_refl _)) y)

end Rule30.TrackLyric.West.Slots
