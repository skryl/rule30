import Rule30.TwoExpandSignalCheck

/-! The 27 western prefixes, checked against the inverse encoder.
The mask ignores the t least significant bits at tick t. Those
are the only tested bits exposed to the unknown eastern data. -/
namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

def word : Mode → Mode → Mode → Nat
  | .hold,.hold,.hold => 0xa7d2789103a9fe9bd943f3b004100acb75eb09127210d5eef670d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.hold,.flip => 0xf619c21103a9fe9bd943f3b004100acb75eb09127210d5eef670d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.hold,.set => 0x5b8d2c1103a9fe9bd943f3b004100acb75eb09127210d5eef670d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.flip,.hold => 0xea93fc55580deb5632cc4cae8a18e69cbf99e351b05f7dae2120d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.flip,.flip => 0x89134175580deb5632cc4cae8a18e69cbf99e351b05f7dae2120d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.flip,.set => 0xcdf7d4f5580deb5632cc4cae8a18e69cbf99e351b05f7dae2120d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.set,.hold => 0x5f8a2881d6b4ab88fe7abcb31b9078f23429b704918d1e8e91e0d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.set,.flip => 0x348a88e1d6b4ab88fe7abcb31b9078f23429b704918d1e8e91e0d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .hold,.set,.set => 0x2acfb961d6b4ab88fe7abcb31b9078f23429b704918d1e8e91e0d916285d3479b1caceae2a5af4a1ecc2e9a3ce3bf217
  | .flip,.hold,.hold => 0x62302d024d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.hold,.flip => 0x8de4fce24d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.hold,.set => 0x5fd70b624d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.flip,.hold => 0x1a81069556379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.flip,.flip => 0x5021d66d56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.flip,.set => 0x678e344d56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.set,.hold => 0xd8d24926b7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.set,.flip => 0x5c12917eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .flip,.set,.set => 0xaa47c5eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
  | .set,.hold,.hold => 0x62302d024d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.hold,.flip => 0x8de4fce24d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.hold,.set => 0x5fd70b624d68818f345d196c196432a3ed9af02038e7759dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.flip,.hold => 0x1a81069556379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.flip,.flip => 0x5021d66d56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.flip,.set => 0x678e344d56379bd548a2822d92e5738e30c4b5d2ed98e3ef4e0b74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.set,.hold => 0xd8d24926b7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.set,.flip => 0x5c12917eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1
  | .set,.set,.set => 0xaa47c5eb7bc2bd14326b628afc5ad585dc8ffd80257299582bb74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a1

def marker := 0x19dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9

def cycle (z : Nat) := (z >>> 1) ^^^ (z ||| (z <<< 1))
def tests (z t : Nat) := ((z ^^^ marker) >>> t)%2^(201-t)==0
def dark (z t : Nat) : Nat → Bool
  | 0 => true
  | i+1 => !tests z t && dark (cycle z) (t+1) i

def valid (a b c : Mode) :=
  let z := word a b c
  check a b c 384 z && (tests z 0 == decide (a=.flip ∧ b=.hold)) &&
    dark (cycle z) 1 ((cmd a).ticks-1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem verify (a b c : Mode) : valid a b c=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Two.Expand.Signal
