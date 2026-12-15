import Rule30.TwoSixValveMux

/-!
The skew is increasing and has at most two places per test on
average. No future slot lies in a protected residue class.
-/
namespace Rule30.Two.Six.Valve.Mux

def skew (i : Nat) := (slots (2*i+1))[i]'(enough i)

variable {t a b i j : Nat}

theorem prior (l : i<(slots t).length) : (slots t)[i]<t := by
  induction t with
  | zero => simp [slots] at l
  | succ t ih =>
    by_cases r : conflict (slots t) t=true
    · simp only [slots,if_pos r] at l ⊢
      exact Nat.lt_succ_of_lt (ih l)
    · simp only [slots,if_neg r] at l ⊢
      by_cases f : i<(slots t).length
      · rw [List.getElem_append_left f];exact Nat.lt_succ_of_lt (ih f)
      have e : i=(slots t).length := by simp only [List.length_append,List.length_singleton] at l;omega
      rw [List.getElem_append_right (by omega)]
      simp only [e,Nat.sub_self,List.getElem_cons_zero,Nat.lt_succ_self]

theorem ordered (h : i<j) (l : j<(slots t).length) :
    (slots t)[i]'(by omega)<(slots t)[j] ∧
    (2≤i → ¬2^i ∣ (slots t)[j]-(slots t)[i]'(by omega)) := by
  induction t with
  | zero => simp [slots] at l
  | succ t ih =>
    by_cases r : conflict (slots t) t=true
    · simp only [slots,if_pos r] at l ⊢
      exact ih l
    · simp only [slots,if_neg r] at l ⊢
      by_cases f : j<(slots t).length
      · rw [List.getElem_append_left f,List.getElem_append_left (Nat.lt_trans h f)]
        exact ih f
      have x : j=(slots t).length := by simp only [List.length_append,List.length_singleton] at l;omega
      have y : i<(slots t).length := by omega
      rw [List.getElem_append_left y,List.getElem_append_right (by omega)]
      simp only [x,Nat.sub_self,List.getElem_cons_zero]
      exact ⟨prior y,fun u d => r (blocked.mpr ⟨i,y,u,prior y,d⟩)⟩

theorem upper (i : Nat) : skew i≤2*i := Nat.le_of_lt_succ (prior (enough i))

theorem distinct (l : i<j) : skew i<skew j ∧ (2≤i → ¬2^i ∣ skew j-skew i) := by
  rw [skew,skew,(grows (show 2*i+1≤2*j+1 by omega)).getElem (enough i)]
  exact ordered l (enough j)

theorem lower (i : Nat) : i≤skew i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (distinct (Nat.lt_succ_self _)).1

theorem below (i : Nat) : skew i<2^i := by
  match i with
  | 0 | 1 | 2 => decide
  | k+3 =>
    have x := Nat.lt_two_pow_self (n:=k)
    have y := upper (k+3)
    rw [Nat.pow_add,show 2^3=8 from rfl]
    omega

theorem separated (h : 2≤i) (l : i<j) (e : a+skew i=b+skew j)
    (x : 2^i ∣ a) (y : 2^j ∣ b) : False := by
  have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt l)) y
  exact (distinct l).2 h (by rw [show skew j-skew i=a-b by omega];exact Nat.dvd_sub x g)

def gap (i : Nat) := skew (i+1)-skew i

theorem offset (i : Nat) : skew i+gap i=skew (i+1) :=
  Nat.add_sub_of_le (Nat.le_of_lt (distinct (Nat.lt_succ_self _)).1)

theorem positive (i : Nat) : 0<gap i :=
  Nat.sub_pos_of_lt (distinct (Nat.lt_succ_self _)).1

end Rule30.Two.Six.Valve.Mux
