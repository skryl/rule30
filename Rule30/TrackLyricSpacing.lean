import Rule30.Cascade

/-! Even unbounded delays do not make one arrival per exponentially
late command compatible with a repeating train of accepted pairs. -/
namespace Rule30.TrackLyric.Sender
set_option Elab.async false

theorem sparse {date : Nat → Nat} (g : ∀k,2^(3*k)≤date k)
    (n : Nat) (f : Nat → Nat) (hi : ∀i,i≤n → f i<2^(3*n))
    (strict : ∀i j,i<j → j≤n → f i<f j) :
    ∃i,i≤n ∧ ¬∃k,date k=f i := by
  apply Classical.byContradiction
  intro h
  have witness (i : Nat) : ∃k,date k=f (min i n) := by
    apply Classical.byContradiction
    exact fun e => h ⟨_,Nat.min_le_right i n,e⟩
  let pick (i : Nat) := Classical.choose (witness i)
  have atPick (i : Nat) : date (pick i)=f (min i n) := Classical.choose_spec (witness i)
  have limit (i : Nat) : pick i<n := by
    apply Nat.lt_of_not_le
    intro l
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 3 l)
    have b := g (pick i)
    rw [atPick] at b
    exact Nat.not_lt.mpr (Nat.le_trans a b) (hi _ (Nat.min_le_right i n))
  obtain ⟨i,j,e,y,z⟩ := Cascade.duplicate n pick limit
  have a := atPick i
  rw [z,atPick,Nat.min_eq_left y,Nat.min_eq_left (by omega : i≤n)] at a
  exact Nat.ne_of_lt (strict _ _ e y) a.symm

theorem gap {date : Nat → Nat} (g : ∀k,2^(3*k)≤date k)
    (s p : Nat) (hp : 0<p) :
    ∃i,i≤(s+p).log2+1 ∧ ¬∃k,date k=s+p*i := by
  let n := (s+p).log2+1
  apply sparse g n (fun i => s+p*i)
  · intro i l
    have a : s+p<2^n := (Nat.log2_lt (by omega : s+p≠0)).mp (Nat.lt_succ_self _)
    have b := Nat.lt_two_pow_self (n:=n)
    have c := Nat.mul_lt_mul_of_pos_right a (by omega : 0<i+1)
    have d := Nat.mul_le_mul_left (2^n) (by omega : i+1≤2^n)
    have e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+n≤3*n)
    rw [Nat.pow_add] at e
    rw [Nat.mul_succ,Nat.add_mul] at c
    omega
  intro i j l _
  have := Nat.mul_lt_mul_of_pos_left l hp
  omega

end Rule30.TrackLyric.Sender
