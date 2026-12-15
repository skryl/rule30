import Rule30.DoubleTapeDigits

/-! The two adjacent data cells below the saved zero bit are themselves
a second arithmetic unit. Check their exact one-operation response. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

def branchWord (q r s u v : Bool) := 4*word true q r (!q) s+2*u.toNat+v.toNat

def lowerStep (q r s u : Bool) :=
  if r then (if q then !u else s) else (!q && u)

def branchTrace (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => branchTrace (evolve (v ||| (stockWord <<< 17)) 101 &&& 131071) i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem branchTable (q r s u v : Bool) :
    branchTrace (branchWord q r s u v) 160 =
      branchWord (!q) (r ^^ q) (s ^^ (q && !r))
        (u ^^ (s && (q == r))) (v ^^ lowerStep q r s u) := by
  cases q <;> cases r <;> cases s <;> cases u <;> cases v <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
