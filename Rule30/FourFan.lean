import Rule30.FourTarget

/-!
Three writes at fixed dates form a nonlinear source for an
unbounded family of later outputs. The first site holds a in
complemented form. The second holds w and the third holds b.
-/
namespace Rule30.Four
open Diamond (Digits borrow)
open Forward (put)
open Diagonal.Packets.Ground (right)

/-- The row just after the third assignment. The three assignments
are at ticks 1, 108 and 552+324k respectively. -/
def setThree (u v : Bool) (p : Digits) (a w : Bool) (k : Nat) (b : Bool) :=
  put (run (steer u v p (!a) w) (clock k+444)) (target k) b

theorem after_three (u v : Bool) (p : Digits) (a w : Bool) (k : Nat) (b : Bool) :
    setThree u v p a w k b=supply a v (Twice.alter p k b) w k := by
  rw [setThree,steered,Bool.not_not]
  exact input _ _ _ _ _ _

theorem unedited (u v : Bool) (p : Digits) (k : Nat) :
    setThree u v p u (v ^^ (!u)) k (p k)=run (seed u v p) (clock k+552) := by
  rw [setThree,ordinary,← run_add,show 108+(clock k+444)=clock k+552 by omega]
  have z := high u v p k 0 (by decide)
  rw [date,if_pos rfl,right,show addr k+↑(clock k+552:Nat)=target k by
    unfold target;omega] at z
  simp only [Nat.not_lt_zero,decide_false,Bool.false_and,Bool.xor_false] at z
  funext i
  rw [put]
  split
  · rename_i h
    subst i
    exact z.symm
  rfl

theorem across (u v : Bool) (p : Digits) (a w : Bool) (k : Nat) (b : Bool)
    (i : Nat) (h : k≤i) :
    let q := Twice.alter p k b
    right (setThree u v p a w k b) (clock (i-k)+30)
      (addr i+↑(clock k)+552)=(q i ^^ ((!(a && w)) && borrow q true i)) := by
  intro q
  have e := after_choice a v q w i 3 (by decide)
  rw [select_three] at e
  rw [after_three,supply,right,← run_add,
    show clock k+444+(clock (i-k)+30)=clock i+date 3-108 by
      rw [show date 3=582 by decide];unfold clock;omega,
    show addr i+↑(clock k)+552+↑(clock (i-k)+30:Nat)=
      addr i+108+↑(clock i+date 3-108:Nat) by
      rw [show date 3=582 by decide];unfold clock;omega]
  exact e

theorem current (u v : Bool) (p : Digits) (a w : Bool) (k : Nat) (b : Bool) :
    right (setThree u v p a w k b) 30 (target k)=
      (b ^^ ((!(a && w)) && borrow p true k)) := by
  have z := across u v p a w k b k (Nat.le_refl k)
  simp only [Nat.sub_self,show clock 0=0 by rfl,Nat.zero_add,Twice.borrow_at,
    show Twice.alter p k b k=b by simp [Twice.alter]] at z
  exact z

private theorem carry_zero (k : Nat) : borrow Twice.zeros true k=true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Twice.carry_step,ih];rfl

private theorem carry_one (k : Nat) (b : Bool) (i : Nat) (h : k<i) :
    borrow (Twice.alter Twice.zeros k b) true i=(!b) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases eq : i=k
    · rw [eq,Twice.carry_step,Twice.borrow_at,carry_zero]
      simp [Twice.alter,Twice.carry]
    rw [Twice.carry_step,ih (by omega)]
    simp [Twice.alter,eq,Twice.carry,Twice.zeros]

theorem broadcast (u v a w b : Bool) (k i : Nat) (h : k<i) :
    let r := setThree u v Twice.zeros a w k b
    right r 30 (target k)=(b ^^ (!(a && w))) ∧
    right r (clock (i-k)+30) (addr i+↑(clock k)+552)=((!(a && w)) && !b) := by
  intro r
  unfold r
  rw [current,carry_zero,across _ _ _ _ _ _ _ _ (Nat.le_of_lt h),carry_one _ _ _ h,
    show Twice.alter Twice.zeros k b i=false by simp [Twice.alter,Twice.zeros,show i≠k by omega]]
  simp

theorem autonomous (u v : Bool) (i : Nat) :
    right (seed u v Twice.zeros) (clock i+582) (addr i)=(!(u && v)) := by
  rw [gate,carry_zero]
  simp [Twice.zeros]

end Rule30.Four
