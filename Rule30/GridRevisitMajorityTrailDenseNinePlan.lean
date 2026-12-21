import Rule30.GridRevisitMajorityTrailDenseNineRead

/-!
The nine freely supplied bits evolve by the same permutation every 128 ticks. After 32 applications all the original cells through the end of the clock return.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine
set_option exponentiation.threshold 18000
set_option maxHeartbeats 13000000
set_option maxRecDepth 64000

def raise : Nat → Nat → Nat
  | 0,w=>w
  | k+1,w=>raise k (tick w)

def map (a : Word) : Word :=
  ⟨block (raise 128 seed) a%512,Nat.mod_lt _ (by decide)⟩

theorem period : raise 4096 seed=seed := by
  decide +kernel

theorem rises : ∀a : Word,block (raise 128 seed) a=guard+(map a).val := by
  decide +kernel

def bit (a : Word) (j : Nat) := a.val.testBit j

theorem action : ∀a : Word,
    bit (map a) 8=(!bit a 8) ∧ bit (map a) 7=(!bit a 7) ∧
    bit (map a) 6=(!(bit a 6 ^^ bit a 7)) ∧
    bit (map a) 5=(!(bit a 5 ^^ (bit a 8 && !bit a 6))) ∧
    bit (map a) 4=(bit a 4 ^^ (bit a 5 && !bit a 8) ^^ (bit a 7 && !bit a 8) ^^ bit a 8) := by
  decide +kernel

def repeatMap (a : Word) : Nat → Word
  | 0=>a
  | k+1=>map (repeatMap a k)

theorem permutation : ∀a : Word,repeatMap a 32=a := by
  decide +kernel

theorem long_cycle : repeatMap 16 16≠16 := by
  decide +kernel

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
