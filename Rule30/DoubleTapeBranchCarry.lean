import Rule30.DoubleTapeBranch

/-! Exact writes into the two rays below both registers.
The enables depend on both data bits of B as well as A and S. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

def transfer (q r s u v : Bool) :=
  if s then (if q then r && (u != v) else (u == v))
  else (q || r) && !v

def deepTransfer (q r s u v w : Bool) :=
  (0x9a66653f6a84bb : Nat).testBit
    (16*(q.toNat+2*r.toNat)+8*s.toNat+2*(u.toNat+2*v.toNat)+w.toNat)

def trail (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => trail (evolve (v ||| (stockWord <<< 19)) 101 &&& 524287) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 96000000 in
theorem transferTable (q r s u v w : Bool) :
    let y := trail (4*branchWord q r s u v+2*w.toNat) 160
    y.testBit 1=(w ^^ transfer q r s u v) ∧ y.testBit 0=deepTransfer q r s u v w := by
  cases q <;> cases r <;> cases s <;> cases u <;> cases v <;> cases w <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
