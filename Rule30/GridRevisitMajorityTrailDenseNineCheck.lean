import Rule30.GridRevisitMajorityTrailDenseWord

/-!
A 21-cell stock appended to nine incoming literals. A packed test advances 512 separate Rule 30 lanes with two guard cells each. Every lane clears its nine-cell payload by tick 1924.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

namespace Nine

set_option exponentiation.threshold 18000
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def stride := 2^32
def units := (2^16384-1)/(stride-1)
def guard := 0x2f12d400
def seed := guard * units + (2^16384*(511*stride-512)+stride) / ((stride-1)*(stride-1))
def band := (2^30-1)*units

def tick (w : Nat) := (w ^^^ ((w >>> 1) ||| (w >>> 2))) &&& band

def clear (w : Nat) :=
  let u:=w ||| (w >>> 1)
  let v:=u ||| (u >>> 2)
  let z:=v ||| (v >>> 4)
  ((z ||| (w >>> 8)) &&& units) ^^^ units

def scan : Nat → Nat → Nat
  | 0,w=>clear w
  | k+1,w=>clear w ||| scan k (tick w)

abbrev Word := Fin 512
def block (w : Nat) (k : Word) := (w >>> (32*k.val))%stride

theorem layout : ∀k : Word,block seed k=guard+k.val ∧ block band k=2^30-1 ∧ units.testBit (32*k.val)=true := by
  decide +kernel

theorem checked : scan 1924 seed=units := by
  decide +kernel

end Nine

end Rule30.Grid.Revisit.Majority.Trail.Dense
