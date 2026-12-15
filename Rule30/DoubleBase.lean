import Rule30.CompassPlane

/-! One right-moving ray per bit, with the leftmost cell in bit zero. -/
namespace Rule30.Double

def H (x : Nat) := x ^^^ ((x >>> 1) ||| (x >>> 2))

def power : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => power n (H x)

theorem power_sweep (n x : Nat) : power n x = Rotor.Front.Pair.Compass.Four.sweep 1 x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [power, Rotor.Front.Pair.Compass.Four.sweep]; exact ih _

end Rule30.Double
