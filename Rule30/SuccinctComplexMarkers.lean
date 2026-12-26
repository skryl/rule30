import Rule30.SuccinctComplexBlocks

/-! Two whole aligned data periods beginning at different
positive block numbers cannot coincide. The first P records
of a sliding two-period window recover its phase. -/
namespace Rule30.Succinct.Complex.Windows
open Nor
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem ordered {w : Word} {C P n : Nat} (u : Layout w C P n P)
    (i j : Nat) (a : i<j) (b : j<n) :
    base P u.D i+P+C≤base P u.D j := by
  have h := Nat.mul_le_mul_right P a
  rw [Nat.succ_mul] at h
  have q := u.grow i j a b
  unfold base
  omega

theorem apart {w : Word} {C P n : Nat} (u : Layout w C P n P)
    (a : 0<C) (i j : Nat) (l : 0<i) (r : i<j) (b : j<n)
    (e : j*P+P≤w.width)
    (same : ∀d<P,w.bit (i*P+d)=w.bit (j*P+d)) : False := by
  have t : i<n := by omega
  have h := u.room i t
  have y := u.grow 0 i l t
  have z := u.grow i j r b
  have step : 0<P := by omega
  let x := j*P+u.D i
  have marked : w.bit x=true := by
    unfold x
    rw [←same _ (by omega)]
    simpa only [base,Nat.add_zero] using u.marked i t 0 step (Nat.dvd_zero C)
  obtain ⟨k,d,f,g⟩ := u.cover x (by unfold x;omega) marked
  have small : k<j := by
    by_cases s : j<k
    · have m := ordered u j k s d
      unfold base at m f
      unfold x at f
      omega
    have m : k≠j := by
      intro hk
      subst k
      unfold base x at f
      omega
    omega
  have m := Nat.mul_le_mul_right P small
  rw [Nat.succ_mul] at m
  have v := u.room k d
  have before : base P u.D k<x := by unfold base x;omega
  let diff := x-base P u.D k-1
  let off := C*(diff/C)
  have m1 : diff%C+off=diff := Nat.mod_add_div _ _
  have m2 := Nat.mod_lt diff a
  have m3 : off<P := by unfold diff at m1;omega
  let y' := base P u.D k+off
  have qa : y'<x ∧ x≤y'+C := by unfold y';unfold diff at m1 m2;omega
  let q := y'-j*P
  have qb : y'=j*P+q := by unfold q;unfold x at qa;omega
  have qc : q<u.D i := by unfold x at qa;omega
  have on : w.bit y'=true := u.marked k d off m3 (Nat.dvd_mul_right C _)
  rw [qb,←same _ (by omega)] at on
  have pr := Nat.mul_le_mul_right P r
  rw [Nat.succ_mul] at pr
  obtain ⟨k',d',f',g'⟩ := u.cover (i*P+q) (by omega) on
  by_cases s : k'<i
  · have hx := ordered u k' i s t
    unfold x at qa
    unfold base at hx g'
    omega
  by_cases se : k'=i
  · rw [se] at f'
    unfold base at f'
    omega
  have hx := ordered u i k' (by omega) d'
  unfold base at hx f'
  omega

theorem pulseSize (P X : Nat) (h : X<P) : (pulse P X).width=P := by
  simp only [pulse,Word.width,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,
    Nat.mul_one]
  omega

theorem pulseHigh (P X i : Nat) : (pulse P X).bit i=true ↔ i=X := by
  have e : (Word.zeros X).width=X := by simp [Word.zeros,Word.width]
  by_cases a : i<X
  · rw [pulse,early _ _ _ (by omega),zeroLow]
    exact iff_of_false (by decide) (by omega)
  rw [pulse,show i=(Word.zeros X).width+(i-X) by omega,late,e]
  by_cases b : i=X
  · subst i;rw [Nat.sub_self,Nat.add_zero];exact iff_of_true rfl rfl
  rw [show i-X=(Word.lit [true]).width+(i-X-1) by
    change _=1+_;omega,late,zeroLow]
  exact iff_of_false (by decide) (by simp [Word.width])

theorem trainHigh (n P X i : Nat) (h : X<P) :
    (train n P X).bit i=true ↔ i<n*P ∧ i%P=X := by
  have e : (Word.copies n (pulse P X)).width=n*P := by rw [Word.width,pulseSize _ _ h]
  by_cases a : i<n*P
  · rw [train,early _ _ _ (by omega),Word.copies_bit _ _ _ (by rwa [pulseSize _ _ h]),
      pulseSize _ _ h,pulseHigh _ _ _,and_iff_right a]
  rw [train,show i=(Word.copies n (pulse P X)).width+(i-n*P) by omega,late,zeroLow]
  exact iff_of_false (by decide) (by omega)

end Rule30.Succinct.Complex.Windows
