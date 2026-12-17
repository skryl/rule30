import Rule30.BobbinLogicEnergyPotential

/-! Almost sure extinction under independent uniform entering cursors,
in finite integer form. The number of surviving histories as a fraction
of all histories tends to zero, even though the mean mass is constant. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
set_option Elab.async false

private theorem stepBound {n R A P s t u v f m : Nat}
    (old : n*(R*R)*s + A*u ≤ P*(A*f+n*(R*m)))
    (survive : t≤A*s) (fresh : R*R*s+v≤A*u+R*(P*m)) :
    (n+1)*(R*R)*t + A*v ≤ P*A*(A*f+(n+1)*(R*m)) := by
  calc
    _ = (n+1)*(R*R)*t + A*v := rfl
    _ ≤ (n+1)*(R*R)*(A*s)+A*v :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ survive) _
    _ = A*(n*(R*R)*s+(R*R*s+v)) := by
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc,
        Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ A*(n*(R*R)*s+(A*u+R*(P*m))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left fresh _)
    _ = A*(n*(R*R)*s+A*u+R*(P*m)) := by rw [Nat.add_assoc]
    _ ≤ A*(P*(A*f+n*(R*m))+R*(P*m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right old _)
    _ = _ := by
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc,
        Nat.mul_left_comm,Nat.mul_comm]

theorem budget (k R : Nat) (h : 2*R≤5^k) (n : Nat) (w : Tape) :
    let L := 36*k
    let A := 5^L
    n*(R*R)*count (n*L) alive w + A*count (n*L) (credit (2*R)) w
      ≤ 5^(n*L)*(A*credit (2*R) w+n*(R*mass w)) := by
  let L := 36*k
  dsimp only
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e := count.mono (n*L) w (block k R h)
    rw [count.add,count.scale,count.concat,count.add,count.scale,count.scale,count.massEq] at e
    rw [Nat.succ_mul n (36*k),Nat.pow_add]
    exact stepBound ih (alive.later w _ _) e

def window (k : Nat) := 4*5^(36*k)*(36*k)

theorem fraction (w : Tape) (k R : Nat) (r : 0<R) (b : 2*R≤5^k) :
    R*count (window k) alive w≤5^(window k)*(2*mass w) := by
  let L := 36*k
  let A := 5^L
  let n := 4*A
  have e := budget k R b n w
  dsimp only at e
  have c : A*credit (2*R) w≤n*(R*mass w) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (credit.bound _ _))
    unfold n
    simp only [←Nat.mul_assoc]
    rw [Nat.mul_assoc A 2 2,show 2*2=4 by rfl,Nat.mul_comm A 4]
    exact Nat.le_refl _
  have d : n*(R*R)*count (window k) alive w≤5^(window k)*(n*(R*mass w)+n*(R*mass w)) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) e)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right c _))
  have f : 0<n*R := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) r
  apply Nat.le_of_mul_le_mul_left _ f
  rw [show n*(R*mass w)+n*(R*mass w)=n*R*(2*mass w) by simp only [Nat.two_mul,Nat.mul_add,Nat.mul_assoc]]
    at d
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using d

def present (u : Tape) := if u=[] then 0 else 1

theorem present.next (w : Tape) : count 1 present w=5*alive w := by
  have f (i : Digit) : present (Branch.sec w i)=alive w := by
    have e : Branch.sec w i=[] ↔ mass w=0 := by
      rw [←mass.length w i]
      exact ⟨fun a => by rw [a];rfl,List.eq_nil_of_length_eq_zero⟩
    simp only [present,alive,e]
  simp only [count,sum,f]
  omega

theorem present.total (w : Tape) (n : Nat) : count (n+1) present w=5*count n alive w := by
  rw [←count.concat,show count 1 present=(fun w =>5*alive w) from funext next,count.scale]

/-- For all sufficiently long phase histories the live fraction is at
most 2 times the number of initial children divided by R. Choose the
smallest k with 2R ≤ 5^k to obtain a polynomial threshold in R. -/
theorem density (w : Tape) (k R H : Nat) (r : 0<R) (b : 2*R≤5^k) (t : window k<H) :
    R*count H present w≤5^H*(2*mass w) := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le t
  rw [e,Nat.succ_add,present.total,Nat.pow_succ',Nat.pow_add]
  have g := Nat.mul_le_mul_left R (alive.later w (window k) j)
  rw [Nat.mul_left_comm R] at g
  have d := Nat.mul_le_mul_left 5 (Nat.le_trans g
    (Nat.mul_le_mul_left _ (fraction w k R r b)))
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using d

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
