import Rule30.FixedQueue
import Rule30.Plan.Packed

/-!
Dynamics of the ideal NAND queue used as the reference for FixedQueue.
For n queue bits and one register, every cycle length is a divisor greater
than one of 2n+1. All these lengths occur. The longest transient has length n
for n = 1,2 and n+2 otherwise.

These are bounds on the decoded machine. They imply no bound on a Rule 30
orbit beyond the times at which that orbit has been shown to implement it.
-/
namespace Rule30.QueuePeriod
open FixedQueue

/-- The bit at the low end of the packed word is the current register. -/
def stream (p : Layout) (s t : Nat) := (iterate p s t).testBit 0

def period (p : Layout) := 2*p.n + 1
def delay (p : Layout) := if p.n ≤ 2 then p.n else p.n + 2

variable {p : Layout} {s : Nat}

private theorem next (p : Layout) (s t : Nat) :
    iterate p s (t+1) = update p (iterate p s t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => exact ih (update p s)

private theorem later (p : Layout) (s t u : Nat) :
    iterate p s (t+u) = iterate p (iterate p s t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [← Nat.add_assoc, next, ih, next]

private theorem high (hs : s < 2^(p.n+1)) (t j : Nat) (hj : p.n < j) :
    (iterate p s t).testBit j = false := by
  induction t generalizing j with
  | zero =>
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hj))
  | succ t ih =>
    rw [next, update, Nat.testBit_or, Nat.testBit_shiftRight, ih _ (by omega)]
    split <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.ne_of_lt hj]

/-- A state is a sliding window of n+1 consecutive register values. -/
theorem window (p : Layout) (s t j : Nat) (hj : j ≤ p.n) :
    (iterate p s t).testBit j = stream p s (t+j) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [show t+(j+1) = t+1+j by omega, ← ih _ (by omega), next, update,
      Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1 j]
    split <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show p.n ≠ j by omega]

private theorem low (v : Nat) :
    (v &&& 3) = 3 ↔ v.testBit 0 = true ∧ v.testBit 1 = true := by
  constructor
  · intro h
    have a := congrArg (fun z : Nat => z.testBit 0) h
    have b := congrArg (fun z : Nat => z.testBit 1) h
    simp only [Nat.testBit_and, show Nat.testBit 3 0 = true by decide,
      show Nat.testBit 3 1 = true by decide, Bool.and_true] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    rcases show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega with rfl|rfl|hj
    · simp [a]
    · simp [b]
    · have z : Nat.testBit 3 j = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show 3 < 2^2 by decide) (Nat.pow_le_pow_right (by decide) hj))
      simp [z]

/-- NAND of this register and the next one is appended at the far end. -/
theorem recurrence (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (t : Nat) :
    stream p s (t+p.n+1) = !(stream p s t && stream p s (t+1)) := by
  rw [show t+p.n+1 = t+1+p.n by omega, ← window _ _ _ _ (Nat.le_refl _), next,
    update, Nat.testBit_or, Nat.testBit_shiftRight, high hs t _ (by omega)]
  simp only [low, window p s t 1 hn]
  change (false || (if stream p s t = true ∧ stream p s (t+1) = true then 0
    else (1 <<< p.n)).testBit p.n) = _
  cases a : stream p s t <;> cases b : stream p s (t+1) <;>
    simp [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Advancing by 2n+1 retains every bit except isolated ones. -/
theorem filter (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (t : Nat) :
    stream p s (t+1+period p) =
      (stream p s (t+1) && (stream p s t || stream p s (t+2))) := by
  have bit (a b c : Bool) : (!(!(a && b) && !(b && c))) = (b && (a || c)) := by
    decide +revert
  rw [show t+1+period p = t+p.n+1+p.n+1 by unfold period; omega, recurrence hn hs,
    show t+p.n+1+1 = (t+1)+p.n+1 by omega, recurrence hn hs (t+1), recurrence hn hs t]
  exact bit _ _ _

/-- Three consecutive NAND outputs cannot be 010. -/
private theorem stable (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (t : Nat) (ht : p.n+2 ≤ t) :
    stream p s (t+period p) = stream p s t := by
  obtain ⟨i,rfl⟩ : ∃ i, t = (i+p.n+1)+1 := ⟨t-(p.n+2),by omega⟩
  have bits (a b c d : Bool) :
      (!(b && c) && (!(a && b) || !(c && d))) = !(b && c) := by decide +revert
  rw [filter hn hs, show i+p.n+1+1 = i+1+p.n+1 by omega,
    show i+p.n+1+2 = i+2+p.n+1 by omega, recurrence hn hs (i+1),
    recurrence hn hs i, recurrence hn hs (i+2)]
  exact bits _ _ _ _

private theorem repeats_bit (hn : 0 < p.n) (hs : s < 2^(p.n+1))
    (t : Nat) (ht : delay p ≤ t) :
    stream p s (t+period p) = stream p s t := by
  unfold delay at ht
  split at ht
  · rename_i small
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [filter hn hs]
    have one (a b : Bool) : (a || !(a && b)) = true := by decide +revert
    have two (a b : Bool) : (b || !(a && b)) = true := by decide +revert
    rcases show p.n = 1 ∨ p.n = 2 by omega with h | h
    · have eq := recurrence hn hs j
      rw [h] at eq
      rw [eq, one, Bool.and_true]
    · have eq := recurrence hn hs (j-1)
      rw [show j-1+p.n+1 = j+2 by omega, show j-1+1 = j by omega] at eq
      rw [eq, two, Bool.and_true]
  · exact stable hn hs t ht

private theorem eq_of_window (hs : s < 2^(p.n+1)) {a b : Nat}
    (eq : ∀ j ≤ p.n, stream p s (a+j) = stream p s (b+j)) :
    iterate p s a = iterate p s b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j ≤ p.n
  · rw [window _ _ _ _ hj, window _ _ _ _ hj, eq _ hj]
  · rw [high hs _ _ (by omega), high hs _ _ (by omega)]

/-- The full state repeats after 2n+1 updates, starting no later than
n+2 updates. For n=1,2 it already repeats starting at update n. -/
theorem eventual (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (t : Nat) (ht : delay p ≤ t) :
    iterate p s (t+period p) = iterate p s t := by
  apply eq_of_window hs
  intro j _
  rw [show t+period p+j = t+j+period p by omega]
  exact repeats_bit hn hs _ (by omega)

/-- All possible observations of the reference state are reached in
the first delay + period updates, counting the initial state. -/
theorem hit_iff (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (test : Nat → Prop) :
    (∃ t, test (iterate p s t)) ↔ ∃ t < delay p + period p, test (iterate p s t) := by
  constructor
  · rintro ⟨t,hit⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < delay p + period p
      · exact ⟨t,lt,hit⟩
      have pos : 0 < period p := by unfold period; omega
      apply ih (t-period p) (by omega)
      rw [← eventual hn hs (t-period p) (by omega), Nat.sub_add_cancel (by omega)]
      exact hit
  · rintro ⟨t,_,hit⟩
    exact ⟨t,hit⟩

/-- Even an implementation valid at every checkpoint would admit a finite
test for any alarm depending only on the n+1 decoded bits at one checkpoint.
No such implementation is assumed elsewhere. -/
theorem readout_iff (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (x : Row)
    (correct : ∀ t, sample p (run x (p.stride*t)) = digits p (iterate p s t))
    (alarm : List Bool → Prop) :
    (∃ t, alarm (sample p (run x (p.stride*t)))) ↔
    ∃ t < delay p + period p, alarm (sample p (run x (p.stride*t))) := by
  simp only [correct]
  exact hit_iff hn hs (fun z => alarm (digits p z))

private theorem repeat_later {b d : Nat} (h : iterate p s (b+d) = iterate p s b)
    (u : Nat) (hu : b ≤ u) : iterate p s (u+d) = iterate p s u := by
  rw [show u+d = b+d+(u-b) by omega, later, h, ← later, show b+(u-b) = u by omega]

/-- Once two states on this deterministic trajectory agree, the entire
future evolves identically. -/
def Returns (p : Layout) (s k : Nat) := ∃ t, iterate p s (t+k) = iterate p s t

theorem Returns.after {k : Nat} (h : Returns p s k) :
    ∃ t, ∀ u ≥ t, iterate p s (u+k) = iterate p s u := by
  obtain ⟨t,eq⟩ := h
  exact ⟨t, repeat_later eq⟩

private theorem Returns.sub {a b : Nat} (ha : Returns p s a) (hb : Returns p s b) (h : b ≤ a) :
    Returns p s (a-b) := by
  obtain ⟨i,hi⟩ := ha.after
  obtain ⟨j,hj⟩ := hb.after
  refine ⟨i+j+b,?_⟩
  rw [show i+j+b+(a-b) = i+j+a by omega, hi (i+j) (by omega), hj (i+j) (by omega)]

/-- Any least positive eventual period of the machine divides 2n+1. -/
theorem least_dvd (hn : 0 < p.n) (hs : s < 2^(p.n+1)) {k : Nat} (kp : 0 < k) (hk : Returns p s k)
    (least : ∀ q, 0 < q → Returns p s q → k ≤ q) : k ∣ period p := by
  have all (q : Nat) (hq : Returns p s q) : k ∣ q := by
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_cases hz : q = 0
      · simp [hz]
      have le := least q (by omega) hq
      have d := ih (q-k) (by omega) (hq.sub hk le)
      simpa [Nat.sub_add_cancel le] using Nat.dvd_add d (Nat.dvd_refl k)
  exact all _ ⟨delay p, eventual hn hs _ (Nat.le_refl _)⟩

/-- An eventual period already works at any state known to lie on a cycle. -/
theorem Returns.on_cycle {b d k : Nat} (h : Returns p s k)
    (pos : 0 < d) (cycle : iterate p s (b+d) = iterate p s b) :
    iterate p s (b+k) = iterate p s b := by
  obtain ⟨t,ht⟩ := h
  have back (m u : Nat) (hu : b ≤ u) (limit : t ≤ u+m) :
      iterate p s (u+k) = iterate p s u := by
    induction m generalizing u with
    | zero => exact repeat_later ht u limit
    | succ m ih =>
      have next := ih (u+d) (by omega) (by omega)
      rwa [show u+d+k = u+k+d by omega, repeat_later cycle (u+k) (by omega),
        repeat_later cycle u hu] at next
  exact back t b (by omega) (by omega)

private theorem initial (p : Layout) (s i : Nat) (hi : i ≤ p.n) :
    stream p s i = s.testBit i := by
  simpa [iterate] using (window p s 0 i hi).symm

private theorem zero_start (p : Layout) (i : Nat) (hi : i ≤ p.n) : stream p 0 i = false := by
  rw [initial p _ i hi]
  simp

private theorem ones (hn : 0 < p.n) (i : Nat) (lo : p.n < i) (hi : i ≤ period p) :
    stream p 0 i = true := by
  unfold period at hi
  obtain ⟨j, hj, rfl⟩ : ∃ j ≤ p.n, i = j+p.n+1 := ⟨i-p.n-1,by omega,by omega⟩
  rw [recurrence hn (Nat.pow_pos (by decide)), zero_start _ j hj]
  rfl

/-- All-zero inputs give the repeating register word consisting of n zeros
and n+1 ones, starting at step one. -/
theorem zero_cycle (hn : 0 < p.n) : iterate p 0 (1+period p) = iterate p 0 1 := by
  have hs : 0 < 2^(p.n+1) := Nat.pow_pos (by decide)
  apply eq_of_window hs
  intro j hj
  rw [show 1+period p+j = j+1+period p by omega,
    show 1+j = j+1 by omega, filter hn hs]
  by_cases lt : j < p.n
  · rw [zero_start _ (j+1) lt]
    rfl
  · rw [ones hn (j+2) (by omega) (by unfold period; omega)]
    simp

/-- The all-zero trajectory attains the maximum possible cycle size. -/
theorem zero_least (hn : 0 < p.n) {k : Nat} (pos : 0 < k) (h : Returns p 0 k) :
    period p ≤ k := by
  have eq := h.on_cycle (show 0 < period p by unfold period; omega) (zero_cycle hn)
  by_cases lt : k < period p
  · have agree (j : Nat) (hj : 1 ≤ j) : stream p 0 (j+k) = stream p 0 j := by
      rw [stream, stream, repeat_later eq j hj]
    by_cases low : k ≤ p.n
    · have bad := agree p.n hn
      rw [zero_start p _ (Nat.le_refl _), ones hn _ (by omega) (by unfold period; omega)] at bad
      contradiction
    · have bad := agree 1 (by decide)
      rw [zero_start p _ hn, ones hn _ (by omega) (by omega)] at bad
      contradiction
  · omega

private theorem isolated (hn : 0 < p.n) (hs : s < 2^(p.n+1)) (i : Nat)
    (a : stream p s i = false) (b : stream p s (i+1) = true) (c : stream p s (i+2) = false) :
    iterate p s (i+1+period p) ≠ iterate p s (i+1) := by
  intro eq
  have bit := filter hn hs i
  rw [a,b,c] at bit
  unfold stream at bit b
  rw [eq,b] at bit
  contradiction

private theorem slow (hn : 0 < p.n) :
    ∃ s < 2^(p.n+1), iterate p s (delay p - 1 + period p) ≠ iterate p s (delay p - 1) := by
  rcases show p.n = 1 ∨ p.n = 2 ∨ 3 ≤ p.n by omega with one | two | big
  · have hs : 0 < 2^(p.n+1) := Nat.pow_pos (by decide)
    refine ⟨0,hs,?_⟩
    rw [show delay p - 1 = 0 by unfold delay; split <;> omega, Nat.zero_add]
    intro eq
    have bad := ones hn (period p) (by unfold period; omega) (Nat.le_refl _)
    unfold stream at bad
    rw [eq] at bad
    simp [iterate] at bad
  · have hs : 2 < 2^(p.n+1) := by rw [two]; decide
    refine ⟨2,hs,?_⟩
    rw [show delay p - 1 = 0+1 by unfold delay; split <;> omega]
    apply isolated hn hs 0 <;> rw [initial _ _ _ (by omega)] <;> decide
  · have hs : 6 < 2^(p.n+1) := Nat.lt_of_lt_of_le (show 6 < 2^4 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨6,hs,?_⟩
    rw [show delay p - 1 = p.n+1 by unfold delay; split <;> omega]
    apply isolated hn hs p.n
    · rw [initial p _ _ (Nat.le_refl _)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 6 < 2^3 by decide)
        (Nat.pow_le_pow_right (by decide) big))
    · have a := recurrence hn hs 0
      rw [Nat.zero_add, initial _ _ 0 (by omega), initial _ _ 1 (by omega)] at a
      exact a
    · have a := recurrence hn hs 1
      rw [show 1+p.n+1 = p.n+2 by omega, initial _ _ 1 (by omega), initial _ _ 2 (by omega)] at a
      exact a

/-- The uniform transient bound is exact. For some input all the states
before the bound are visited only once on the infinite trajectory. -/
theorem delay_sharp (hn : 0 < p.n) :
    ∃ s < 2^(p.n+1), ∀ t < delay p, ∀ k > 0, iterate p s (t+k) ≠ iterate p s t := by
  obtain ⟨s,hs,bad⟩ := slow hn
  refine ⟨s,hs,?_⟩
  intro t ht k hk eq
  have h : Returns p s (period p) := ⟨delay p, eventual hn hs _ (Nat.le_refl _)⟩
  exact bad (repeat_later (h.on_cycle hk eq) _ (by omega))

/-- The register cannot stay constant forever because NAND(x,x) negates x. -/
theorem no_fixed (hn : 0 < p.n) (hs : s < 2^(p.n+1)) : ¬ Returns p s 1 := by
  intro h
  obtain ⟨t,eq⟩ := h
  have same (j : Nat) : stream p s (t+j) = stream p s t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, stream, repeat_later eq (t+j) (by omega)]
      exact ih
  have bad := same (p.n+1)
  rw [← Nat.add_assoc, recurrence hn hs, same 1] at bad
  cases v : stream p s t <;> simp [v] at bad

/-- Adding a whole number of register periods to a queue length does not
change the recurrence on that periodic input. Fill the longer queue from
the repeating zero-input cycle of the shorter one. -/
private theorem extend_cycle {q : Layout} (hn : 0 < p.n) (hq : 0 < q.n)
    (m : Nat) (size : p.n = q.n + period q * m) :
    ∃ s < 2^(p.n+1), ∀ t, stream p s t = stream q 0 (1+t) := by
  let s := Plan.Packed.pack (fun i => stream q 0 (1+i)) (p.n+1)
  have hs : s < 2^(p.n+1) := Plan.Packed.pack_lt ..
  have repeated (t k : Nat) :
      stream q 0 (1+t+period q*k) = stream q 0 (1+t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, stream, repeat_later (zero_cycle hq) _ (by omega)]
      exact ih
  refine ⟨s,hs,?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t ≤ p.n
    · rw [initial _ _ _ small]
      simp [s, Plan.Packed.pack_bit, show t < p.n+1 by omega]
    obtain ⟨j,rfl⟩ : ∃ j, t = j+p.n+1 := ⟨t-p.n-1,by omega⟩
    rw [recurrence hn hs, ih j (by omega), ih (j+1) (by omega),
      show 1+(j+p.n+1) = 1+(j+q.n+1)+period q*m by omega, repeated,
      show 1+(j+q.n+1) = (1+j)+q.n+1 by omega, recurrence hq (Nat.pow_pos (by decide)),
      Nat.add_assoc 1 j 1]

private theorem quotient {d : Nat} (hd : 1 < d) (h : d ∣ period p) :
    ∃ q : Layout, 0 < q.n ∧ period q = d ∧ ∃ m, p.n = q.n + period q*m := by
  obtain ⟨a,ha⟩ := h
  unfold period at ha
  have parity : (d%2)*(a%2)%2 = 1 := by
    rw [← Nat.mul_mod, ← ha]
    omega
  have dodd : d%2 = 1 := by
    by_cases z : d%2 = 0
    · simp [z] at parity
    · omega
  have aodd : a%2 = 1 := by
    by_cases z : a%2 = 0
    · simp [z] at parity
    · omega
  let q := { p with n := d/2 }
  have length : q.n = d/2 := rfl
  have eq : period q = d := by unfold period; omega
  refine ⟨q,by omega,eq,a/2,?_⟩
  have mult : d*a = d*(2*(a/2)+1) := by congr 1; omega
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at mult
  rw [eq]
  omega

/-- The smallest positive gap at which a state occurs again. -/
def Least (p : Layout) (s d : Nat) :=
  0 < d ∧ Returns p s d ∧ ∀ k, 0 < k → Returns p s k → d ≤ k

theorem has_least (hn : 0 < p.n) (hs : s < 2^(p.n+1)) : ∃ d, Least p s d := by
  have reduce (q : Nat) (pos : 0 < q) (h : Returns p s q) : ∃ d, Least p s d := by
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_cases shorter : ∃ k < q, 0 < k ∧ Returns p s k
      · obtain ⟨k,lt,kp,hk⟩ := shorter
        exact ih k lt kp hk
      · refine ⟨q,pos,h,?_⟩
        intro k kp hk
        exact Nat.le_of_not_lt (fun lt => shorter ⟨k,lt,kp,hk⟩)
  exact reduce (period p) (by unfold period; omega) ⟨delay p, eventual hn hs _ (Nat.le_refl _)⟩

/-- Every divisor greater than one of 2n+1 occurs as the least period for some
initial state, and these are all the possible cycle lengths. -/
theorem spectrum (hn : 0 < p.n) (d : Nat) :
    (∃ s < 2^(p.n+1), Least p s d) ↔ 1 < d ∧ d ∣ period p := by
  constructor
  · rintro ⟨s,hs,pos,h,least⟩
    have ne : d ≠ 1 := by rintro rfl; exact no_fixed hn hs h
    exact ⟨by omega, least_dvd hn hs pos h least⟩
  · rintro ⟨hd,dvd⟩
    obtain ⟨q,hq,rfl,m,size⟩ := quotient hd dvd
    obtain ⟨s,hs,eq⟩ := extend_cycle hn hq m size
    refine ⟨s,hs,by omega,⟨0,?_⟩,?_⟩
    · apply eq_of_window hs
      intro j _
      rw [eq, eq, show 1+(0+period q+j) = (1+(0+j))+period q by omega, stream,
        repeat_later (zero_cycle hq) _ (by omega)]
      rfl
    · intro k pos h
      obtain ⟨t,ht⟩ := h
      apply zero_least hq pos
      refine ⟨1+t,?_⟩
      apply eq_of_window (Nat.pow_pos (by decide))
      intro j _
      rw [show 1+t+k+j = 1+(t+j+k) by omega, show 1+t+j = 1+(t+j) by omega, ← eq, ← eq,
        stream, repeat_later ht _ (by omega)]
      rfl

end Rule30.QueuePeriod
