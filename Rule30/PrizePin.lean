import Rule30.CenterMasks

/-!
A held one forces five more pairs in 44 ticks. The single-pair
bound of nine ticks is sharp, but five consecutive worst cases
cannot occur. The exterior is unconstrained even during the check.
-/
namespace Rule30.Plan.Pinned
open Center Center.Masks Center.Reverse

private def back (a : Nat) : Nat → Nat
  | 0 => a
  | t+1 => pre 18 true (back a t)

private def target := zeroes 18 8 &&& (full 18 ^^^ zeroes 18 9)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private theorem table : back target 44 = full 18 := by decide +kernel

variable {x : Row} {i : Int}

private theorem follow (high : Held x i) (a t : Nat)
    (hit : (back a t).testBit (word x (i+1) 18)) :
    a.testBit (word (run x t) (i+1) 18) := by
  induction t generalizing x with
  | zero => exact hit
  | succ t ih =>
    rw [Nat.add_comm, run_add]
    apply ih (high.after 1)
    rw [back] at hit
    conv at hit => lhs; rw [← show x i = true from high 0]
    exact pre_step x i _ _ hit

theorem five_pairs (high : Held x i) :
    run x 44 (i+9) = false ∧ run x 44 (i+10) = true := by
  have h := follow high target 44 (by rw [table, full_bit, decide_eq_true (short _ _ _)])
  have lt := short (run x 44) (i+1) 18
  rw [target, Nat.testBit_and, Nat.testBit_xor, full_bit, decide_eq_true lt,
    zeroes_bit (by decide) lt, zeroes_bit (by decide) lt,
    word_bit _ _ (by decide), word_bit _ _ (by decide),
    show i+1+↑(8:Nat) = i+9 by omega, show i+1+↑(9:Nat) = i+10 by omega] at h
  cases a : run x 44 (i+9) <;> cases b : run x 44 (i+10) <;> simp_all

/-- The speed estimate saves one tick for every five pairs crossed. -/
theorem fast_pair (high : Held x i) (n u : Nat) (pos : 0 < n)
    (ready : 9*n ≤ u + n/5) :
    run x u (i+2*n-1) = false ∧ run x u (i+2*n) = true := by
  induction n using Nat.strongRecOn generalizing x i u with
  | ind n ih =>
    by_cases small : n < 5
    · have h := nine (spread (high.after (u-9*n)) (n-1))
      rw [← run_add, ← run_add, show u-9*n+(9*(n-1)+9) = u by omega,
        show i + 2*↑(n-1)+1 = i+2*n-1 by omega,
        show i + 2*↑(n-1)+2 = i+2*n by omega] at h
      exact h
    by_cases eq : n = 5
    · have h := five_pairs (high.after (u-44))
      rw [← run_add, show u-44+44 = u by omega] at h
      rwa [show i+2*n-1 = i+9 by omega, show i+2*n = i+10 by omega]
    have next : Held (run x 44) (i+10) := by
      intro t
      rw [← run_add, Nat.add_comm, run_add]
      exact (five_pairs (high.after t)).2
    have h := ih (n-5) (by omega) next (u-44) (by omega) (by omega)
    rw [← run_add, show 44+(u-44)=u by omega, show i+10+2*↑(n-5)=i+2*n by omega] at h
    exact h

end Rule30.Plan.Pinned
