import Rule30.TransitFrontTruth
import Rule30.CompassFourMemory

/-!
Each of the 32,768 four-bit physical controllers runs on a row with
arbitrarily high carry rays. At every such address from 15 on, the
two neighboring gate inputs on the right display all four possible
values alongside every finite assignment to the higher storage cells.
-/
namespace Rule30.Transit.Front
open Ruler Rotor.Front.Pair.Compass.Four
open Memory (snapshot memory clock ray)
open Odometer (Clock blank)

variable (k : Key) (s : State)

theorem addresses : Rays (seed k s) 8192 (ray k s) := by
  intro i
  let c := clock k s
  have mem : c.state (2^i) = memory (snapshot k s (16*2^i)) := by
    simp only [Clock.state,c,Memory.clock]
    exact Memory.returns k s (2^i)
  have eq : frame (seed k s) (8192*2^i)=snapshot k s (16*2^i) := by
    rw [snapshot,← Nat.mul_assoc]
  rw [eq]
  constructor
  · have hi := c.high i
    rw [mem] at hi
    have neg : ray k s i<0 := by unfold ray;omega
    rw [seed.blank k s _ (.inl neg)]
    change memory (snapshot k s (16*2^i)) (c.tap i)≠false
    rw [hi];decide
  intro j hj
  by_cases lo : j<0
  · have lt : (-1-j).toNat<c.tap i := by change -1-(c.tap i:Int)<j at hj;omega
    have q := c.prior i _ lt
    rw [mem,memory,show (-1:Int)-↑(-1-j).toNat=j by omega] at q
    rw [seed.blank _ _ j (.inl lo)]
    exact q
  have eq := (snapshot.ready k s (2^i) j.toNat).trans (seed.ready k s j.toNat).symm
  rwa [Int.toNat_of_nonneg (by omega)] at eq

theorem memory_complete {i : Nat} (hi : 15≤i) :
    Complete (seed k s) 8192 (ray k s) i := by
  have h := (Memory.fresh k s i).2.1
  exact (addresses k s).full (Memory.first k s) (by omega)

end Rule30.Transit.Front
