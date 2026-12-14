import Rule30.NandFuseRun

/-!
A fixed sparse layout places all selected instructions in the
same phase at the same tick. This timing also works after simultaneous
replacement of their data and control bits.
-/
namespace Rule30.NandFuse.Array
open Pulse BlockReturn

def stage (k : Nat) := 3*k+1
def period (i : Nat) := delay 3 (404+498*i)
def key : Nat → Nat
  | 0 => 0
  | i+1 => key i + period (stage (key i))
def slot (i : Nat) := stage (key i)

variable {i n : Nat}

theorem key_lt (h : i < n) : key i < key n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a : 0 < period (stage (key n)) := Nat.two_pow_pos _
    rw [key]
    by_cases eq : i=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem key_le (h : i ≤ n) : key i ≤ key n := by
  by_cases e : i=n
  · rw [e];omega
  exact Nat.le_of_lt (key_lt (by omega))

theorem slot_le (h : i ≤ n) : slot i ≤ slot n := by
  have := key_le h
  unfold slot stage
  omega

theorem spacing (h : i < n) :
    left (slot n)+498 ≤ left (slot i) := by
  have := key_lt h
  unfold left slot stage
  omega

theorem divides (h : i ≤ n) : period (slot i) ∣ period (slot n) := by
  have := slot_le h
  exact Nat.pow_dvd_pow 2 (by omega : 3+(404+498*slot i) ≤ 3+(404+498*slot n))

theorem aligned (h : i ≤ n) : period (slot i) ∣ 324*(slot n-slot i) := by
  induction n with
  | zero => rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i ≤ n := by omega
    have mon := slot_le le
    have e : slot (n+1)=slot n+3*period (slot n) := by
      unfold slot stage
      rw [key];unfold stage;omega
    rw [show slot (n+1)-slot i=slot n-slot i+3*period (slot n) by omega,Nat.mul_add]
    exact Nat.dvd_add (ih le)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (divides le) _) _)

def span (n : Nat) := period (slot n)
def date (n phase : Nat) := clock (slot n) + phase * span n

theorem gap (n phase : Nat) : date n (phase+1) = date n phase + span n := by
  unfold date
  rw [Nat.succ_mul,Nat.add_assoc]

theorem separated (n phase : Nat) : date n phase + 324 < date n (phase+1) := by
  have h : 324 < span n := Nat.lt_of_lt_of_le (by decide : 324 < 2^9)
    (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ 3+(404+498*slot n)))
  rw [gap];omega

theorem repeat_cells {r : Row} (h : Blank r (3:Nat)) (hi : i ≤ n) (t phase : Nat) :
    Above (left (slot i)-11) (cell r (phase*span n+t)) (cell r t) := by
  have mon := slot_le hi
  intro j hj
  have bound : -(↑(404+498*slot n:Nat):Int) ≤ j := by unfold left at hj;omega
  induction phase with
  | zero => simp
  | succ k ih =>
    rw [show (k+1)*span n+t = k*span n+t+span n by rw [Nat.succ_mul];omega,
      span,period,periodic h _ _ _ bound]
    exact ih

theorem common {r : Row} (h : Blank r (3:Nat)) (hi : i ≤ n) (phase t : Nat) :
    Above (left (slot i)-11) (cell r (date n phase+t)) (cell r (clock (slot i)+t)) := by
  have mon := slot_le hi
  obtain ⟨k,e⟩ := aligned hi
  have eq : date n phase+t = phase*span n + (clock (slot n)+t) := by unfold date;omega
  rw [eq]
  intro j hj
  rw [repeat_cells h hi _ _ j hj]
  have d : clock (slot n)+t=k*span i+(clock (slot i)+t) := by
    unfold span clock;rw [Nat.mul_comm k,← e];omega
  rw [d]
  exact repeat_cells h (Nat.le_refl i) _ _ j hj

private def seek (f : Nat → Three) (k : Nat) : Nat → Three
  | 0 => f 0
  | l+1 => if key (l+1) = k then f (l+1) else seek f k l

def spread (f : Nat → Three) (k : Nat) := seek f k k

theorem found (f : Nat → Three) (i : Nat) : spread f (key i) = f i := by
  have ge : i ≤ key i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h : key i < key (i+1) := key_lt (Nat.lt_succ_self i)
      omega
  have e (k : Nat) (le : i ≤ k) : seek f (key i) k = f i := by
    induction k with
    | zero => rw [show i=0 by omega,seek]
    | succ k ih =>
      by_cases eq : i=k+1
      · rw [eq,seek,if_pos rfl]
      rw [seek,if_neg (Nat.ne_of_gt (key_lt (by omega : i<k+1)))]
      exact ih (by omega)
  exact e _ ge

end Rule30.NandFuse.Array
