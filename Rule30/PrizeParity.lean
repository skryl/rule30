import Rule30.PrizeDigits

/-!
Parity separation for autonomous left integers.

Each positive input grows one bit per tick. Comparing the parity traces
of two different iterates must therefore expose a discrepancy no later
than the most significant bit of the larger iterate. Under the five-digit
condition the even-tick divisibility events recover both parities of a
cycle, hence these events cannot become periodic either.
-/

namespace Rule30.Center.Parity
open Boundary Nested Survivors

variable {u v a b m n t : Nat}

private theorem next_width (lo : 2^n ≤ u) (hi : u < 2^(n+1)) :
    2^(n+1) ≤ Boundary.next u ∧ Boundary.next u < 2^(n+1+1) := by
  have on : u.testBit n = true := by
    have eq : u / 2^n = 1 := by
      rw [Nat.pow_succ] at hi
      apply Nat.div_eq_of_lt_le <;> omega
    rw [Nat.testBit_to_div_mod,eq]
    rfl
  constructor
  · apply Nat.le_of_not_lt
    intro lt
    have h := Nat.testBit_lt_two_pow lt
    have lt' : u < 2^(1+(n+1)) := Nat.lt_of_lt_of_le hi
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Boundary.next,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow lt',Nat.testBit_lt_two_pow hi,
      decide_eq_true (show n+1 ≥ 1 by omega),Nat.add_sub_cancel,on] at h
    contradiction
  · rw [Nat.pow_succ]
    apply Nat.xor_lt_two_pow (n:=n+1+1)
    · rw [Nat.shiftRight_eq_div_pow,Nat.pow_succ]
      omega
    · apply Nat.or_lt_two_pow
      · rw [Nat.pow_succ]
        omega
      · rw [Nat.shiftLeft_eq,Nat.pow_succ]
        omega

/-- The binary length grows by exactly one bit at every tick. -/
theorem width (pos : 0 < u) (t : Nat) :
    2^(u.log2+t) ≤ orbit u t ∧ orbit u t < 2^(u.log2+t+1) := by
  induction t with
  | zero => exact ⟨Nat.log2_self_le (by omega),Nat.lt_log2_self⟩
  | succ t ih => exact next_width ih.1 ih.2

private theorem orbit_add (u a b : Nat) : orbit (orbit u a) b = orbit u (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [orbit,ih,← Nat.add_assoc,orbit]

private theorem trace_low (eq : ∀ i < n, head u i = head v i) :
    u % 2^n = v % 2^n := by
  have all (i : Nat) (lt : i < n) : u.testBit i = v.testBit i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact (wedge (n:=i) (x:=u) (y:=v) (fun j hj => ih j hj (by omega))
        i 0 (by omega)).mp (eq i lt)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : j < n
  · rw [all j h]
  · simp [h]

/-- Every pair of starting times has a finite, explicit disagreement
deadline, with no assumptions on the physical right exterior. -/
theorem parity_break (pos : 0 < u) (lt : a < b) :
    ∃ j ≤ u.log2+b, head u (a+j) ≠ head u (b+j) := by
  apply Classical.byContradiction
  intro none
  have same (j : Nat) (le : j < u.log2+b+1) : head (orbit u a) j = head (orbit u b) j := by
    rw [head,head,orbit_add,orbit_add]
    exact Classical.byContradiction fun ne => none ⟨j,by omega,ne⟩
  have eq := trace_low same
  have early : orbit u a < 2^(u.log2+b) := Nat.lt_of_lt_of_le (width pos a).2
    (Nat.pow_le_pow_right (by decide) (by omega))
  have later := width pos b
  rw [Nat.mod_eq_of_lt (by omega : orbit u a < 2^(u.log2+b+1)),Nat.mod_eq_of_lt later.2] at eq
  omega

theorem parity_aperiodic (pos : 0 < u) (N p : Nat) (hp : 0 < p) :
    ¬∀ t ≥ N, head u (t+p) = head u t := by
  obtain ⟨j,_,ne⟩ := parity_break pos (by omega : N < N+p)
  intro rep
  apply ne
  rw [show N+p+j=N+j+p by omega,rep _ (by omega)]

/-- Whether the even iterate is a multiple of four. -/
def event (u k : Nat) := decide (orbit u (2*k) % 4 = 0)

private theorem truncate (u : Nat) (h : t+m ≤ n) :
    orbit (u % 2^n) t % 2^m = orbit u t % 2^m := by
  exact (Digits.orbit_mod_iff
    (Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 2 (by omega : t ≤ n))) m).mpr
    (Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 2 h))

private theorem small : ∀ x : Fin 16, Digit x.val →
    x.val.testBit 0 = !(decide (x.val % 4 = 0) || decide (orbit x.val 2 % 4 = 0)) ∧
    (orbit x.val 1).testBit 0 = !decide (x.val % 4 = 0) := by
  unfold Digit
  decide +kernel

private theorem decode_pair (ok : Digit u) :
    u.testBit 0 = !(decide (u % 4 = 0) || decide (orbit u 2 % 4 = 0)) ∧
    (orbit u 1).testBit 0 = !decide (u % 4 = 0) := by
  have ok' : Digit (u % 16) := by simpa [Digit] using ok
  have h := small ⟨u % 16,by omega⟩ ok'
  have a : orbit (u % 16) 1 % 2 = orbit u 1 % 2 := truncate (n:=4) (m:=1) u (by decide)
  have b : orbit (u % 16) 2 % 4 = orbit u 2 % 4 := truncate (n:=4) (m:=2) u (by decide)
  simp only [Nat.testBit_zero,a,b,show u % 16 % 2 = u % 2 by omega,
    show u % 16 % 4 = u % 4 by omega] at h ⊢
  exact h

/-- Two adjacent events reconstruct the two parities of the first cycle. -/
theorem event_pair (ok : ∀ k, Digit (orbit u (2*k))) (k : Nat) :
    head u (2*k) = !(event u k || event u (k+1)) ∧
    head u (2*k+1) = !event u k := by
  have h := decode_pair (ok k)
  rw [orbit_add,orbit_add,← Nat.mul_succ] at h
  exact h

/-- A hypothetical infinite survivor of the scalar test must have
aperiodic events even without a physical alternating phase. -/
theorem event_break (ok : ∀ k, Digit (orbit u (2*k))) (lt : a < b) :
    ∃ j ≤ u.log2/2+b+1, event u (a+j) ≠ event u (b+j) := by
  have pos : 0 < u := by
    by_cases eq : u = 0
    · subst u
      exact False.elim ((by unfold Digit; decide : ¬Digit 0) (ok 0))
    omega
  obtain ⟨j,le,ne⟩ := parity_break pos (by omega : 2*a < 2*b)
  apply Classical.byContradiction
  intro none
  have eq (i : Nat) (hi : i ≤ u.log2/2+b+1) : event u (a+i) = event u (b+i) :=
    Classical.byContradiction fun bad => none ⟨i,hi,bad⟩
  let k := j/2
  have e : j=2*k ∨ j=2*k+1 := by unfold k; omega
  apply ne
  rcases e with even|odd
  · rw [even,← Nat.mul_add,← Nat.mul_add,(event_pair ok _).1,(event_pair ok _).1,
      eq k (by omega),Nat.add_assoc a k 1,Nat.add_assoc b k 1,eq (k+1) (by omega)]
  · rw [odd,← Nat.add_assoc,← Nat.add_assoc,← Nat.mul_add,← Nat.mul_add,
      (event_pair ok _).2,(event_pair ok _).2,eq k (by omega)]

theorem event_aperiodic (ok : ∀ k, Digit (orbit u (2*k))) (N p : Nat) (hp : 0 < p) :
    ¬∀ k ≥ N, event u (k+p) = event u k := by
  obtain ⟨j,_,ne⟩ := event_break ok (by omega : N < N+p)
  intro rep
  apply ne
  rw [show N+p+j=N+j+p by omega,rep _ (by omega)]

/-- The 22 input bits immediately above the forced residue 596. -/
def window (u : Nat) := (u % 2^34) >>> 12

private def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => tally p j + (p j).toNat

def ones (u : Nat) := tally (fun j => (window u).testBit j) 22

/-- Count a run of ones at its least significant bit. -/
def runs (u : Nat) :=
  tally (fun j => (window u).testBit j &&
    !(decide (0 < j) && (window u).testBit (j-1))) 22

private def accept (u : Nat) :=
  decide (7 ≤ ones u ∧ ones u ≤ 18 ∧ 3 ≤ runs u ∧
    160182868 ≤ u % 2^34 ∧ u % 2^34 ≤ 17071616596)

-- Exactly 233 candidates out of 4^11 possibilities, checked in the kernel.
set_option maxHeartbeats 1800000 in
private theorem certificate : (Digits.candidates 11).all accept = true := by
  decide +kernel

/-- A necessary condition on all inputs, with no upper bound on
their size. Only the first sixteen even ticks are used. -/
theorem survivor_window (pre : u % 4096 = 596)
    (ok : ∀ k ≤ 15, Digit (orbit u (2*k))) :
    7 ≤ ones u ∧ ones u ≤ 18 ∧ 3 ≤ runs u ∧
      160182868 ≤ u % 2^34 ∧ u % 2^34 ≤ 17071616596 := by
  have mem : u % 2^34 ∈ Digits.candidates 11 := by
    apply Digits.mem_candidates.mpr
    refine ⟨?_,Nat.mod_lt _ (by decide),fun k lt => ?_⟩
    · rw [Nat.mod_mod_of_dvd u (by decide : 4096 ∣ 2^34)]
      exact pre
    · have eq : orbit (u % 2^34) (2*k) % 16 = orbit u (2*k) % 16 :=
        truncate (m:=4) u (by omega)
      unfold Digit
      rw [eq]
      exact ok k (by omega)
  have necessary := List.all_eq_true.mp certificate _ mem
  unfold accept at necessary
  simpa only [ones,runs,window,Nat.mod_mod,decide_eq_true_eq] using necessary

/-- Infinitely many inputs are covered, including all with at most two
runs of ones, or with fewer than seven ones, in the indicated window.
Arbitrarily many higher bits may be set. -/
theorem escape_of_window (pre : u % 4096 = 596)
    (bad : ones u < 7 ∨ 18 < ones u ∨ runs u < 3 ∨
      u % 2^34 < 160182868 ∨ 17071616596 < u % 2^34) :
    ∃ k ≤ 15, ¬Digit (orbit u (2*k)) := by
  apply Classical.byContradiction
  intro none
  have ok (k : Nat) (le : k ≤ 15) : Digit (orbit u (2*k)) :=
    Classical.byContradiction fun fail => none ⟨k,le,fail⟩
  have h := survivor_window pre ok
  omega

end Rule30.Center.Parity
