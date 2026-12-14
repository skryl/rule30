import Rule30.Crossing.Window

/-!
One fixed orbit creates more and more simultaneously active banks.
The addresses are independent of the requested number of banks.
The i-th bank has enough program to run for an unbounded number
of rounds as i grows. No initial patches depend on the horizon.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

theorem dyadic (x : Row) (p : Int) (blank : ∀ i : Int, p < i → x i = false)
    (e t a : Nat) (dt : 2^e ∣ a) (i : Int) (hi : p-i < e) :
    front x (t+a) i = front x t i := by
  have once (s : Nat) : front x (s+2^e) i = front x s i := by
    have eq (u : Nat) : Cascade.frame x p u (p-i) = front x u i := by
      rw [Cascade.frame,front];congr 1;omega
    rw [← eq,← eq]
    exact Cascade.prefix_period x p blank e s (p-i) hi
  obtain ⟨n,rfl⟩ := dt
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,once,ih]

def radius (k : Nat) := 65+104*k
def period (k : Nat) := 2^(radius k)
def slot : Nat → Nat
  | 0 => 0
  | n+1 => slot n + 3*period (slot n)

def address (i : Nat) : Int := -52*slot i
def sweep (n : Nat) := 36*slot n
def clock := seed true false

theorem spaced (i : Nat) : 2*slot i+2 < slot (i+1) := by
  have lt : radius (slot i) < period (slot i) := Nat.lt_two_pow_self
  rw [slot]
  unfold radius at lt
  omega

theorem earlier {i n : Nat} (le : i ≤ n) : slot i ≤ slot n := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n le ih =>
    have h := spaced n
    change slot i ≤ slot (n+1)
    omega

theorem far {i n : Nat} (lt : i < n) : 2*slot i+2 < slot n :=
  Nat.lt_of_lt_of_le (spaced i) (earlier lt)

theorem enough (i : Nat) : i ≤ slot i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := spaced i;omega

theorem divides {i n : Nat} (le : i ≤ n) : period (slot i) ∣ period (slot n) :=
  Nat.pow_dvd_pow 2 (by unfold radius;have := earlier le;omega)

theorem elapsed {i n : Nat} (le : i ≤ n) : period (slot i) ∣ sweep n - sweep i := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have d := Nat.dvd_trans (divides le) (Nat.dvd_mul_left _ 108)
    have a := earlier le
    rw [show sweep (n+1) - sweep i = (sweep n - sweep i) + 108*period (slot n) by
      unfold sweep;rw [slot];omega]
    exact Nat.dvd_add ih d

/-- The active frontier still has its complete, infinite left program. -/
theorem fresh (n : Nat) : Recorded (stride clock (slot n)) true false := by
  cases n with
  | zero => rw [slot,stride_zero];exact initialized _ _
  | succ n =>
    have h : 3 ∣ slot n := by
      induction n with
      | zero => exact ⟨0,rfl⟩
      | succ n ih => rw [slot];exact Nat.dvd_add ih (Nat.dvd_mul_right ..)
    obtain ⟨m,h⟩ := h
    have p : 0 < period (slot n) := Nat.pow_pos (by decide)
    rw [slot,show slot n + 3*period (slot n) =
      2+true.toNat-false.toNat+3*(m+period (slot n)-1) by simp;omega]
    exact restored true false _

/-- At each sweep the same controller is simultaneously ready
at every earlier address. The rightmost bank remains available
while the frontier opens new ones. -/
theorem simultaneous (n i : Nat) (le : i ≤ n) :
    Window (atSite (front clock (sweep n)) (address i)) (slot i+1) true false := by
  apply ((fresh i).window (slot i+1)).same
  intro j lo _
  change front clock (sweep n) (address i+j) = front clock (sweep i) (address i+j)
  have a : sweep i ≤ sweep n := by unfold sweep;have := earlier le;omega
  have t := dyadic clock 12 (right true false) (radius (slot i)) (sweep i)
    (sweep n-sweep i) (elapsed le) (address i+j) (by unfold address radius;omega)
  rwa [Nat.add_sub_of_le a] at t

/-- The physical windows do not overlap in a common row. -/
theorem separate {i j : Nat} (ne : j ≠ i) (k : Int)
    (lo : address i-52*(↑(slot i)+1) ≤ k) (hi : k ≤ address i+12) :
    k ≠ address j ∧ k ≠ address j+4 := by
  unfold address at *
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have := far lt;omega
  · have := far gt;omega

end Rule30.PhaseReader.Memory.Route.Cycle
