import Rule30.Arithmetic

/-!
Picking binary digits in a unitriangular strip. If the orbit of the
blank tape never returns and we know a finite witness at each power
of two, there is an explicit decoder for any requested precision.
The decoder works after any common unitriangular observation delay.
-/
namespace Rule30.Odometer
open Arithmetic

def blank : Tape := fun _ => false

structure Clock where
  step : Transform
  lawful : Unitriangular step
  bound : Nat → Nat
  live : ∀ i, iterate step (2^i) blank (bound i) = true

/-- The first high bit up to and including j, defaulting to j. -/
def first (v : Tape) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let k := first v j
    if v k then k else j+1

theorem first_spec (v : Tape) (j : Nat) :
    first v j ≤ j ∧ Agree (first v j) v blank ∧
    (v (first v j) = false → first v j = j) := by
  induction j with
  | zero => exact ⟨Nat.le_refl _, fun i hi => by simp [first] at hi, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨le,prior,last⟩ := ih
    rw [first]
    split
    · rename_i eq
      exact ⟨by omega,prior,by simp [eq]⟩
    · rename_i ne
      refine ⟨Nat.le_refl _,?_,fun _ => rfl⟩
      intro i hi
      have low := Bool.eq_false_iff.mpr ne
      have e := last low
      by_cases lt : i < first v j
      · exact prior i lt
      rw [show i = first v j by omega]
      exact low

namespace Clock
variable (c : Clock)

def state (m : Nat) := iterate c.step m blank
def tap (i : Nat) := first (c.state (2^i)) (c.bound i)

theorem bounded (i : Nat) : c.tap i ≤ c.bound i := (first_spec ..).1

theorem prior (i : Nat) : Agree (c.tap i) (c.state (2^i)) blank := (first_spec ..).2.1

theorem high (i : Nat) : c.state (2^i) (c.tap i) = true := by
  have p := (first_spec (c.state (2^i)) (c.bound i)).2.2
  change c.state (2^i) (c.tap i) = false → c.tap i = c.bound i at p
  by_cases e : c.state (2^i) (c.tap i) = false
  · rw [p e]
    exact c.live i
  cases a : c.state (2^i) (c.tap i) <;> simp_all

variable {delay : Transform}

def sample (delay : Transform) (m i : Nat) := delay (c.state m) (c.tap i)

theorem same (hd : Unitriangular delay) (m i : Nat) :
    Agree (c.tap i) (delay (c.state (m+2^i))) (delay (c.state m)) := by
  rw [Nat.add_comm,state,iterate_add]
  exact ((c.lawful.power m).comp hd).preserve (c.prior i)

theorem flip (hd : Unitriangular delay) (m i : Nat) :
    c.sample delay (m+2^i) i = !c.sample delay m i := by
  have eq := ( (c.lawful.power m).comp hd) _ _ _ (c.prior i)
  rw [c.high] at eq
  unfold sample
  rw [Nat.add_comm,state,iterate_add]
  apply (show ∀ a b : Bool, a ≠ b → a = !b by decide)
  simpa [blank,state] using eq

theorem grows (i : Nat) : c.tap i < c.tap (i+1) := by
  have idOk : Unitriangular id := fun _ _ _ _ => rfl
  have start : c.sample id 0 i = false := rfl
  have e := c.flip idOk (2^i) i
  rw [← Nat.mul_two,← Nat.pow_succ,show 2^i = 0+2^i by omega,
    c.flip idOk, start] at e
  have low : c.state (2^(i+1)) (c.tap i) = false := e
  have earlier := c.same idOk (2^i) i
  rw [← Nat.mul_two,← Nat.pow_succ] at earlier
  by_cases lt : c.tap i < c.tap (i+1)
  · exact lt
  have hi := c.high (i+1)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt lt) with eq | before
  · rw [eq,low] at hi
    contradiction
  · have no := (earlier _ before).trans (c.prior i _ before)
    change c.state (2^(i+1)) (c.tap (i+1)) = false at no
    rw [no] at hi
    contradiction

theorem increasing {i j : Nat} (h : i < j) : c.tap i < c.tap j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · exact eq ▸ c.grows i
    exact Nat.lt_trans (ih (by omega)) (c.grows j)

theorem preserve (hd : Unitriangular delay) (m : Nat) {i j : Nat} (h : i < j) :
    c.sample delay (m+2^j) i = c.sample delay m i :=
  c.same hd m j _ (c.increasing h)

theorem periodic (hd : Unitriangular delay) (m n k : Nat) {i : Nat} (h : i < n) :
    c.sample delay (m+2^n*k) i = c.sample delay m i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,c.preserve hd _ h,ih]

/-- Read n raw cells. Recover the phase, low digit first. -/
def decode (delay : Transform) (raw : Tape) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let m := decode delay raw i
    if c.sample delay m i = raw (c.tap i) then m else m+2^i

theorem exact_phase (hd : Unitriangular delay) (raw : Tape) (n m : Nat) (lt : m < 2^n)
    (ok : ∀ i < n, raw (c.tap i) = c.sample delay m i) :
    c.decode delay raw n = m := by
  induction n generalizing m with
  | zero => simp [decode] at lt ⊢; omega
  | succ n ih =>
    rw [decode]
    have last := ok n (by omega)
    by_cases small : m < 2^n
    · rw [ih _ small (fun i hi => ok i (by omega))]
      simp [last]
    · let k := m-2^n
      rw [Nat.pow_succ] at lt
      have e : m = k+2^n := by unfold k; omega
      rw [e] at ok last ⊢
      have prev (i : Nat) (hi : i < n) : raw (c.tap i) = c.sample delay k i :=
        (ok i (by omega)).trans (c.preserve hd _ hi)
      rw [ih k (by omega) prev]
      rw [c.flip hd] at last
      simp [last]

theorem read (hd : Unitriangular delay) (raw : Tape) (n m : Nat)
    (ok : ∀ i < n, raw (c.tap i) = c.sample delay m i) :
    c.decode delay raw n = m % 2^n := by
  refine c.exact_phase hd _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) ?_
  intro i hi
  rw [ok i hi]
  have p := c.periodic hd (m%2^n) n (m/2^n) hi
  rw [Nat.mod_add_div] at p
  exact p

end Clock
end Rule30.Odometer
