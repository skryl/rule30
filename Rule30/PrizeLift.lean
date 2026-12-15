import Rule30.CenterLift3

/-!
The last six ticks of a blank cone supply a spatial period divisible
by 24. Every earlier triple of ticks then costs at most one doubling,
using the finite-interval version of the three-step lifting theorem.
-/
namespace Rule30.Center.Lift3

variable {x : Row} {a b : Int} {t : Nat}

def scale (n : Nat) := 24 * 2^n

theorem scale_pos (n : Nat) : 0 < scale n :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private theorem double (n : Nat) : scale (n+1) = 2 * scale n := by
  unfold scale
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem batch (n : Nat)
    (h : Spatial (run x (3*n+6)) (a+↑(3*n+6)) (b+↑(3*n+6)+42*↑(scale n)) 1) :
    Spatial x a b (scale n) := by
  induction n generalizing x a b with
  | zero =>
    change Spatial x a b (Lift.factor 3 * 1)
    apply Lift.even
    intro j lo hi
    change j ≤ b+6+12*24 at hi
    apply h j lo
    change j ≤ b+6+42*24
    omega
  | succ n ih =>
    rw [double] at h ⊢
    apply three (show 24 ∣ scale n from ⟨_,rfl⟩)
    apply ih
    rw [← run_add, show 3+(3*n+6) = 3*(n+1)+6 by omega,
        show a+3+↑(3*n+6) = a+↑(3*(n+1)+6) by omega,
        show b+42*↑(scale n)+3+↑(3*n+6)+42*↑(scale n) =
          b+↑(3*(n+1)+6)+42*↑(2*scale n) by omega]
    exact h

/-- Round up to the next complete triple by advancing the blank interval.
Each extra step consumes one site from each end. -/
theorem blank (enough : 6 ≤ t)
    (off : ∀ j, a+t ≤ j → j ≤ b+t+42*↑(scale ((t-4)/3))+5 → run x t j = false) :
    Spatial x a b (scale ((t-4)/3)) := by
  let n := (t-4)/3
  have clear (u : Nat) (j : Int)
      (lo : a+t+u ≤ j) (hi : j+u ≤ b+t+42*↑(scale n)+5) :
      run x (t+u) j = false := by
    induction u generalizing j with
    | zero => exact off j (by omega) (by unfold n at *; omega)
    | succ u ih =>
      rw [← Nat.add_assoc, run, step, ih _ (by omega) (by omega),
        ih j (by omega) (by omega), ih _ (by omega) (by omega)]
      rfl
  apply batch n
  intro j lo hi
  let u := 3*n+6-t
  have small : u ≤ 2 := by unfold u n; omega
  have eq : 3*n+6 = t+u := by unfold u n; omega
  rw [eq, clear u j (by omega) (by omega), clear u (j+↑(1:Nat)) (by omega) (by omega)]

end Rule30.Center.Lift3
