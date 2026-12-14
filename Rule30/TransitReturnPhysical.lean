import Rule30.TransitFactorCost
import Rule30.TransitReturnExact
import Rule30.TransitTapPhysical

/-!
Run an actual strip under a recurring finite Rule 30 exterior. With p the
exterior return time, let v count p-tick passes until the controller first
returns. At times p*v*k the whole remaining register is acted on by the
k-th power of a single table, subject to the profile of that controller
cycle when the initial clock residue is zero.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes
open Transit (X path steps seed)

variable {y : X} {p h n m : Nat}

/-- One uninterrupted Rule 30 orbit for every initial storage word.
The n controller sites stay in correspondence with their original sites
and the m storage sites start immediately after them. -/
theorem physical_cycle (z : steps y p = y) (x a : Tape) (n m k : Nat) :
    let f := scan (path y p)
    let t := p * (period f x n * k)
    ∀ i, i < n+m → run (seed (n+m) y (join n x a)) t (↑t-(i:Int)) =
      join n x (iterate (descend f x n) k a) i := by
  dsimp only
  intro i lt
  rw [registered z _ _ _ _ lt,cycle (packet _)]

/-- Also the first *positive* return in passes, uniformly over all
initial contents of the additional register. -/
theorem physical_first (z : steps y p = y) (x a : Tape) (n m k : Nat)
    (small : k < period (scan (path y p)) x n)
    (occurs : ∀ i, i < n → run (seed (n+m) y (join n x a)) (p*k)
      (↑(p*k)-(i:Int)) = x i) : k=0 := by
  apply first (packet (path y p)) _ small
  intro i hi
  have q := occurs i hi
  rw [registered z _ _ _ _ (by omega)] at q
  exact (((packet _).power k).preserve (head n x a) i hi).symm.trans q

theorem physical_profile (y : X) (d : 2^h ∣ p) (l : n+m ≤ 2^(h+1)) (x : Tape) :
    let f := scan (path y p)
    Profile (report (tap f x) n).phase m (descend f x n) := by
  dsimp only
  rw [← status_clear]
  exact ((clear_iff (packet _)).mpr (flat_period y d l)).descend x

end Rule30.Controlled.Exact.Lift
