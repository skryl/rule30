import Rule30.DoubleGuardCore

/-!
A word q at distance d before the terminal word y satisfies
power d q = y >>> d. This relation composes in the same direction
as appending more bits. Injectivity allows the last part to be removed.
-/
namespace Rule30.Double

def observe (q : Nat) := if q%512=167 then 3-(q >>> 9)%4 else 0

namespace Guard

def Span (x y d : Nat) := power d x = y >>> d

variable {x y z d m n : Nat}

theorem Span.zero (h : Span x y 0) : x=y := by
  simpa only [Span,power,Nat.shiftRight_zero] using h

theorem Span.add (h : Span x y m) (g : Span y z n) : Span x z (m+n) := by
  unfold Span at *
  rw [power_plus,h,← power_shift,g,← Nat.shiftRight_add,Nat.add_comm n m]

theorem Span.cut (h : Span x z (m+n)) (g : Span y z n) : Span x y m := by
  unfold Span at *
  apply power_inj (n:=n)
  rw [← power_plus,h,← power_shift,g,← Nat.shiftRight_add,Nat.add_comm n m]

theorem Span.insert (x v : Nat) (hv : v<2) : Span x (2*H x+v) 1 := by
  change H x = _ >>> 1
  rw [Nat.shiftRight_eq_div_pow]
  omega

def fill (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => 2*H (fill x k)

theorem fill_span (x n : Nat) : Span x (fill x n) n := by
  induction n with
  | zero => simp [Span,fill,power]
  | succ n ih => exact ih.add (Span.insert _ 0 (by decide))

theorem fill_clean (lt : d<n) (e : Span y (fill x n) d) : y%512≠167 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero =>
      rw [e.zero,fill]
      omega
    | succ d =>
      exact ih (d:=d) (by omega) (e.cut (Span.insert (fill x n) 0 (by decide)))

/-- Correct behaviour of a tag, including absence of an unlabelled marker. -/
def Match (q t : Nat) := observe q=t ∧ (q%512=167 ↔ t≠0)

theorem miss {q : Nat} (h : q%512≠167) : Match q 0 := by
  simp [Match,observe,h]

end Guard
end Rule30.Double
