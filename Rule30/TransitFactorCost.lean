import Rule30.TransitFactorCodes
import Rule30.TransitExactCost

/-!
Count the independent bits in the possible register actions seen at a
controller return. The three profiles remove zero, floor(n/2), or n
bits from the zero-residue code, respectively.
-/
namespace Rule30.Controlled.Exact.Lift.Factor
open Codes

theorem costs (n : Nat) :
    size n .clear = offset n ∧
    size n .one + n/2 = offset n ∧
    size n .blocked + n = offset n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := offset_formula n
    have p := offset_formula (n+1)
    rw [Nat.pow_succ _ (n+1)] at p
    change 1+(size n .clear+size n .one) = _ ∧
      1+(size n .clear+size n .blocked)+(n+1)/2 = _ ∧
      0+(size n .one+size n .blocked)+(n+1) = _
    omega

end Rule30.Controlled.Exact.Lift.Factor
