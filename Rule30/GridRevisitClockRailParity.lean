import Rule30.GridRevisitClockRailCounterRestart

/-!
A fixed cadence for arithmetic with a parity digit. Every code has
exactly 905 raw rays and spends 43 periods, regardless of operand.
The marker is high for even counts. A flipped marker moves between
the two parities. A conditional extra period carries into the count.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

inductive Op
  | inc | dec | hold | toggle | raiseOdd | raiseEven | lowerOdd | lowerEven
  deriving DecidableEq

def Op.bits : Op → Nat
  | .inc => 0x18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e501eaecf203d6d9e407abb3c80f56d9e407ae1f293d5d9e501eaecf24d845c7fca7696234d6d2c469bfa633bf1feb87cbddbee1dfc2c35da135b4b00ef13d5c3e501eb87ca4f5767901eba9bc18525c760c2a2e3c18525c760
  | .dec => 0x18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8ff94ed2c469ada588d35fd2c469b68f767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eaecf203d6d9e501eba9bc18525c760c2a2e3c1854971e0c2a2e3c1854971e0c2a2e3c18525c760
  | .hold => 0x18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e407ae1f293d5b679407ae1f280f56d9e501eba9bc18545c760c28bc88d35fd31026b696234dfd2cb0c80f5b67901eb87ca4f5767926c22e3c185261dfc2a2e3c18586bb426b696204d6d2c469afe9633bf1feb87cbddbee1df
  | .toggle => 0x18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e407ae1f293d40c45f0a8b8ec18549877f0a92e3bf8586bb426b696234d7f4b11a6fe98a34d7f4b11a6fe98813532899f293d5d9e407ae1f293d40c45f0a8b8ec18549877f0a8b8ec1854971a81bfa633bf1feb87cbddbee1df
  | .raiseOdd => 0x18586bb426b69601de27abb3c80f5c3e527ab6cf280f56e20b00a4c3b061525c7830a4c3b0614971e0c292e3b06149877f0a8b8f061525c7830a2f2234db47bb3c80f5767901eb87cbddbee1dfc2c35da135b4b00ef13d5c3e501eb87ca4f5767901eba9bc18525c760c2a2e3c18525c760
  | .raiseEven => 0x18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8ff94ed2c03bc4f5767949eaecf203d6d9e407ae1f280f56d9e501eba9bc18525c6a06fe98a34d7f4b19df8ff5c3e527abb3c80f5c3e501eba9bc18525c7830a4b8ec185261dfc2a2e3c18525c760
  | .lowerOdd => 0x18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8efe15171d830a8b8efe15171d830a8b8efe15171d830a8b8ff94ed2c03bc4f5767949eaecf203d6e20b00a4c3b06149877f0a8b8ff94ed2c469b68f767901eadb3ca4f5767901eadb3cbddbee1df
  | .lowerEven => 0x18586bb426b69601de27abb3c9361171e0c292e3bf8545c7830a4b8ff94ed2c469ada588d35fd2c469b68f767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eaecf203d6d9e501eba9bc18525c760c2a2e3c1854971e0c2a2e3c1854971e0c2a2e3c18525c760

def Op.periods : Op → Bool → Nat
  | .inc,b => if b then 43 else 44
  | .dec,b => if b then 42 else 43
  | .hold,_ => 43
  | .toggle,_ => 43
  | .raiseOdd,b => if b then 43 else 44
  | .raiseEven,b => if b then 44 else 43
  | .lowerOdd,b => if b then 43 else 42
  | .lowerEven,b => if b then 42 else 43

def Op.marker : Op → Bool → Bool
  | .inc,b | .dec,b | .toggle,b => !b
  | _,b => b

def Transport (o : Op) (b : Bool) :=
  ∀ {x : Tape} {n i : Nat}, 2≤n → Primed x n pulse (15*i) (Turn.lead b) →
    Window x n 905 o.bits.testBit →
    Primed x (n+905) pulse (15*(i+o.periods b)) (Turn.lead (o.marker b))

namespace Proof

/- One 40-bit entry per step, low order first. Fields 0–4 and 5–9
record the width minus two and tick gain. Bits 10–14 select the
next clock. Higher bits store the next marker in base three, low
trit first with a leading one to preserve its length. -/

def clocks : List Trace := [
  digits "202122120021200",
  digits "212020212121210",
  digits "212002021221200",
  digits "212212002120020",
  digits "202021212121021",
  digits "200202122120021",
  digits "221200212002021",
  digits "202121212102120",
  digits "020212212002120",
  digits "212121210212020",
  digits "212121021202021",
  digits "212102120202121",
  digits "210212020212121",
  digits "021202021212121",
  digits "021200202122120",
  digits "200212002021221",
  digits "021221200212002",
  digits "120202121212102",
  digits "120020212212002",
  digits "122120021200202",
  digits "020212121210212",
  digits "002021221200212",
  digits "212002120020212",
  digits "021212121021202",
  digits "121212102120202",
  digits "121210212020212",
  digits "121021202021212",
  digits "102120202121212",
  digits "002120020212212",
  digits "120021200202122"]

def unpack : Nat → Nat → Trace
  | 0,_ => []
  | k+1,v =>
    if v≤1 then [] else
      (if v%3=0 then cold else if v%3=1 then warm else hot)::unpack k (v/3)

def node (v : Nat) : Path :=
  ⟨v%32,v/32%32,clocks[v/1024%32]?.getD [],unpack 12 (v/32768)⟩

def route : Nat → Nat → Forward.Track
  | 0,_ => []
  | k+1,v => node (v%2^40)::route k (v >>> 40)

end Proof

end Rule30.Grid.Revisit.ClockRail.Parity
