import Rule30.BobbinLogicAffineDenominator

/-! The sweep allowance may depend arbitrarily on the step number.
The represented values, the rest of the program and the trajectory
may determine the layout and the actual number of sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
set_option Elab.async false

structure Machine where
  B : Nat
  live : Nat → Nat → State → Prop
  init : ∀n,0<n → ∃s,live 0 n s
  format : ∀j n s,live j n s → Shows B n s

/-- A step from f(n) to n, only prompted at positive targets. -/
def Performs (M : Machine) (f cost : Nat → Nat) :=
  ∀j n s,0<n → M.live j (f n) s →
    ∃k,k≤cost j ∧ M.live (j+1) n (turns s k)

def rise (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => f (rise f n k)

def total (cost : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cost j + total cost (j+1) k

variable {M : Machine} {f cost : Nat → Nat}

private theorem live_rise (pos : ∀n,0<n → 0<f n) {n : Nat} (h : 0<n) (k : Nat) :
    0 < rise f n k := by
  induction k with
  | zero => exact h
  | succ k ih => exact pos _ ih

private theorem chain (a : Performs M f cost) (pos : ∀n,0<n → 0<f n)
    (j k n : Nat) (s : State) (h : 0<n) (e : M.live j (rise f n k) s) :
    ∃i,i≤total cost j k ∧ M.live (j+k) n (turns s i) := by
  induction k generalizing j s with
  | zero => exact ⟨0,Nat.le_refl _,e⟩
  | succ k ih =>
    obtain ⟨r,l,d⟩ := a _ _ _ (live_rise pos h k) e
    obtain ⟨t,u,g⟩ := ih _ _ d
    refine ⟨r+t,Nat.add_le_add l u,?_⟩
    rw [turns.add,show j+(k+1)=j+1+k by omega]
    exact g

theorem path (a : Performs M f cost) (pos : ∀n,0<n → 0<f n)
    (k n : Nat) (h : 0<n) :
    Reaches M.B (total cost 0 k) (rise f n k) n := by
  obtain ⟨s,c⟩ := M.init _ (live_rise pos h k)
  obtain ⟨i,l,d⟩ := chain a pos 0 k n s h c
  exact ⟨s,i,M.format _ _ _ c,l,M.format _ _ _ d⟩

theorem onlyFive (d : Nat) (p : 0<d) (a : Performs M (d * ·) cost) : Power d := by
  let H := total cost 0 M.B
  let n := 5^H*point M.B H 0
  have u := path a (fun _ x => Nat.mul_pos p x) M.B n
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
  have r (k : Nat) : rise (d * ·) n k=d^k*n := by
    induction k with
    | zero => rw [rise,Nat.pow_zero,Nat.one_mul]
    | succ k ih => rw [rise,Nat.pow_succ',ih,Nat.mul_assoc]
  rw [r,show d^M.B*n=5^H*(d^M.B*point M.B H 0) from Nat.mul_left_comm ..] at u
  exact denominator M.B H d p u

theorem noDecrement : ¬Performs M (· + 1) cost := by
  intro a
  let k := M.B+1
  let H := total cost 0 k
  let t := point M.B H k
  have pos : 0<M.B := by
    obtain ⟨s,h⟩ := M.init 1 (by decide)
    obtain ⟨_,_,x,y,_⟩ := M.format _ _ _ h
    exact Nat.lt_of_lt_of_le x y
  have gap : k < 5^H*t := by
    have d := Nat.le_mul_of_pos_left k pos
    have g := Nat.le_mul_of_pos_left t (Nat.pow_pos (by decide : 0<5) (n:=H))
    unfold t point at *
    omega
  let n := 5^H*t-k
  have u := path a (fun _ _ => Nat.succ_pos _) k n (Nat.sub_pos_of_lt gap)
  have r (m : Nat) : rise (· + 1) n m=n+m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [rise,ih,Nat.add_assoc]
  rw [r,show n+k=5^H*t from Nat.sub_add_cancel (Nat.le_of_lt gap)] at u
  exact decrement (Nat.lt_succ_self M.B) (Nat.le_of_lt gap) u

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
