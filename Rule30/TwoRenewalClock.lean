import Rule30.TwoMachine

/-!
Each side independently debits one at each visit and reloads to
its own fixed value on zero. The first joint zero of two such
clocks will be the halting event of an ordinary counter table.
-/
namespace Rule30.Two.Renewal

abbrev Signal := Nat → Bool

def debit (a x : Nat) := if x=0 then a else x-1
def amount (a x : Nat) := iterateSource (debit a) x
def due (a x : Nat) : Signal := fun n => decide (amount a x n=0)

theorem tick (a x n : Nat) : amount a x (n+1)=amount a (debit a x) n := rfl

theorem cyclic (a n : Nat) :
    a≤n ∧ a+1 ∣ n-a ↔ a+1 ∣ n+1 := by
  by_cases h : a≤n
  · rw [and_iff_right h,show n+1=n-a+(a+1) by omega,
      ←Nat.dvd_add_iff_left (Nat.dvd_refl (a+1))]
  exact iff_of_false (fun u => h u.1) (fun u => h (by
    have := Nat.le_of_dvd (show 0<n+1 by omega) u;omega))

theorem zero (a x n : Nat) : amount a x n=0 ↔ x≤n ∧ a+1 ∣ n-x := by
  induction n generalizing x with
  | zero =>
    change x=0 ↔ x≤0 ∧ a+1 ∣ 0-x
    simp
  | succ n ih =>
    rw [tick,ih]
    cases x
    · simp [debit,cyclic]
    simp [debit]

theorem marks (a x n : Nat) : due a x n=true ↔ x≤n ∧ a+1 ∣ n-x := by
  rw [due,decide_eq_true_eq,zero]

structure Repeats (f : Signal) (start period : Nat) : Prop where
  pos : 0<period
  step : ∀ n, start≤n → f (n+period)=f n

theorem regular (a x : Nat) : Repeats (due a x) x (a+1) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro n h
  rw [Bool.eq_iff_iff,marks,marks,and_iff_right h,
    and_iff_right (show x≤n+(a+1) by omega),
    show n+(a+1)-x=n-x+(a+1) by omega,←Nat.dvd_add_iff_left (Nat.dvd_refl _)]

theorem Repeats.mul {f : Signal} {m p : Nat} (c : Repeats f m p) (k : Nat)
    {n : Nat} (h : m≤n) : f (n+p*k)=f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,c.step _ (by omega),ih]

def Joint (f g : Signal) (n : Nat) := f n=true ∧ g n=true
def First (f g : Signal) (n : Nat) := Joint f g n ∧ ∀ i, i<n → ¬Joint f g i

variable {f g : Signal} {x y n p q : Nat}

theorem Repeats.bound (a : Repeats f x p) (b : Repeats g y q) (h : First f g n) :
    n<max x y+p*q := by
  apply Nat.lt_of_not_ge
  intro u
  let i := n-p*q
  have pos := Nat.mul_pos a.pos b.pos
  have e : i+p*q=n := by unfold i;omega
  have r : i+q*p=n := by rw [Nat.mul_comm q p,e]
  apply h.2 i (by unfold i;omega)
  exact ⟨(a.mul q (n:=i) (by omega)).symm.trans (by rw [e];exact h.1.1),
    (b.mul p (n:=i) (by omega)).symm.trans (by rw [r];exact h.1.2)⟩

theorem First.unique (h : First f g n) {k : Nat} (b : First f g k) : n=k := by
  rcases Nat.lt_trichotomy n k with l|l|l
  · exact False.elim (b.2 n l h.1)
  · exact l
  exact False.elim (h.2 k l b.1)

theorem earliest (h : Joint f g n) : ∃ k, k≤n ∧ First f g k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i<n ∧ Joint f g i
    · obtain ⟨i,l,c⟩ := b
      obtain ⟨k,w,z⟩ := ih i l c
      exact ⟨k,by omega,z⟩
    exact ⟨n,Nat.le_refl _,h,fun i l e => b ⟨i,l,e⟩⟩

theorem aligned (a b n : Nat) :
    Joint (due a a) (due b b) n ↔ Nat.lcm (a+1) (b+1) ∣ n+1 := by
  rw [Joint,marks,marks,cyclic,cyclic]
  exact ⟨fun h => Nat.lcm_dvd h.1 h.2,
    fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩⟩

theorem lcm_positive (a b : Nat) : 0<Nat.lcm (a+1) (b+1) := by
  apply Nat.pos_of_ne_zero
  intro h
  have e := Nat.gcd_mul_lcm (a+1) (b+1)
  rw [h,Nat.mul_zero] at e
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)) e.symm

theorem first_period (a b n : Nat) :
    First (due a a) (due b b) n ↔ n+1=Nat.lcm (a+1) (b+1) := by
  let l := Nat.lcm (a+1) (b+1)
  have pos : 0<l := lcm_positive _ _
  have e : First (due a a) (due b b) (l-1) := by
    refine ⟨(aligned _ _ _).mpr (by rw [show l-1+1=l by omega];exact Nat.dvd_refl _),?_⟩
    intro i h s
    have m : l≤i+1 := Nat.le_of_dvd (by omega) ((aligned _ _ _).mp s)
    omega
  change _ ↔ n+1=l
  constructor
  · intro h
    have := h.unique e
    omega
  intro h
  rw [show n=l-1 by omega]
  exact e

end Rule30.Two.Renewal
