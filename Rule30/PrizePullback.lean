import Rule30.PrizeBlank
import Rule30.PrizeLiftFour

/-!
Compose the exact finite tree of blank preimages with the general
period lift. After removing groups of four the remaining horizon lies
between L-3 and L, so no extra forward padding is needed.
-/
namespace Rule30.Center.Blank

variable {x : Row} {a b : Int} {p s t L : Nat}

private theorem earlier (n : Nat) (div : 24 ∣ p)
    (last : ∀ (y : Row) (c d : Int),
      (∀ j, c+s ≤ j → j ≤ d+s+3*↑(p*L)+p → run y s j = false) →
        Spatial y c d p)
    (off : ∀ j, a+↑(4*n+s) ≤ j →
      j ≤ b+↑(4*n+s)+3*↑(p*L)+74*↑(p*2^n) → run x (4*n+s) j = false) :
    Spatial x a b (p*2^n) := by
  induction n generalizing x a b with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_add] at off ⊢
    apply last
    exact fun j lo hi => off j lo (by omega)
  | succ n ih =>
    have fact : p*2^(n+1)=2*(p*2^n) := by rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2]
    rw [fact] at off ⊢
    apply LiftFour.four (Nat.dvd_mul_right_of_dvd div _)
    apply ih
    intro j lo hi
    rw [← run_add,show 4+(4*n+s)=4*(n+1)+s by omega]
    apply off j <;> omega

/-- Period of the initial row forced by a sufficiently wide blank. -/
def period (t : Nat) :=
  if t ≤ 17 then 12 else if t ≤ 65 then 24 else 24 * 2^((t-62)/4)

theorem period_pos (t : Nat) : 0 < period t := by
  unfold period
  split
  · decide
  split
  · decide
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- In addition to the final period itself. -/
def extra (t : Nat) :=
  if t ≤ 17 then 36*t else if t ≤ 65 then 72*t else 3*(24*65)+73*period t

theorem pullback
    (off : ∀ j, a+t ≤ j → j ≤ b+t+↑(extra t)+↑(period t) → run x t j = false) :
    Spatial x a b (period t) := by
  by_cases small : t ≤ 17
  · simp [extra,period,small] at off ⊢
    exact twelve small off
  by_cases medium : t ≤ 65
  · simp [extra,period,small,medium] at off ⊢
    exact twenty_four medium off
  simp only [extra,period,if_neg small,if_neg medium] at off ⊢
  let n := (t-62)/4
  let s := t-4*n
  have le : s ≤ 65 := by unfold s n; omega
  have eq : 4*n+s = t := by unfold s n; omega
  apply earlier (s:=s) (L:=65) n (Nat.dvd_refl 24)
  · intro y c d h
    exact twenty_four le (fun j lo hi => h j lo (by omega))
  intro j lo hi
  rw [eq] at lo hi ⊢
  apply off j lo
  unfold n at hi
  omega

end Rule30.Center.Blank
