import Rule30.CouplerStripeSwitchDistance

/-! Six independently loaded sites. The finite packed field
starts at ray 140 and receives the true western temporal boundary. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

def fixed : Nat := 0x3ff0496b2217fea086434c2fdde3c59d400ff5a811c76

def load (m : Input) :=
  fixed ||| (m.u.toNat <<< 48) ||| (m.v.toNat <<< 49) |||
  (m.a.toNat <<< 92) ||| (m.b.toNat <<< 93) |||
  (m.c.toNat <<< 139) ||| (m.d.toNat <<< 140)

def field (m : Input) (j : Int) :=
  if j<140 then background j else (load m).testBit (j-140).toNat

def A (m : Input) := m.u || m.v
def B (m : Input) := m.a || m.b
def C (m : Input) := m.c || m.d

def code (m : Input) := ((!A m) && (!B m),(!A m) && (B m || !C m))
def prior (m : Input) := (!A m) && (B m || C m)

def gap (m : Input) : Nat :=
  if A m then 57 else if B m then 248 else if C m then 188 else 179

def push (v : Nat) (q : Bool) :=
  ((v <<< 2) ||| q.toNat) ^^^ ((v <<< 1) ||| v)

def frame (m : Input) : Nat → Nat
  | 0 => load m
  | n+1 => push (frame m n) (bit 3 n)

def gate (v : Nat) (j : Nat) := (v.testBit j,v.testBit (j+1))

def test (m : Input) (v : Nat) (b : Bool) :=
  gate v 141 == code m && v.testBit 143 == b && !(v.testBit 144)

def checks (m : Input) :=
  let r := frame m 1
  let z := frame m 294
  r.testBit 49 == A m && r.testBit 93 == B m && r.testBit 140 == C m &&
  (frame m 24).testBit 93 == ((!A m) && B m) &&
  (frame m 30).testBit 140 == ((!B m) && (!C m)) &&
  (frame m 45).testBit 140 == (B m || C m) &&
  (frame m 117).testBit 139 == (A m || B m) &&
  (frame m 117).testBit 140 == (A m || ((!B m) && C m)) &&
  test m (frame m 296) (prior m) && test m (frame m 300) (!prior m) &&
  (frame m 308)%2^249 == z%2^249 &&
  ((frame m 301 ^^^ z)%2^(gap m+1) == 2^gap m)

end Rule30.WriteChain.Switch.Triple
