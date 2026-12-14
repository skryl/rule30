import Rule30.MiniToffoli

/-!
The exact 75-bit window before the late operation. A 37-tick
Rule 30 cone lies inside this window. The four long checks use
only the unmodified three-site layout with its data bit set to zero.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)
open Packet Plan.Packed

def packed (x h : Bool) :=
  evolve segment 9 ^^^ (if x then 0 else 2^25720) ^^^ (if h then 0 else 2^40)

def beforeWindow (x h : Bool) : Nat :=
  match x,h with
  | false,false => 0x4235baf235d0f7dac9e
  | true,false => 0x27789cf235d0f7dac9e
  | false,true => 0x4235baf22e4b3b0dfbd
  | true,true => 0x27789cf22e4b3b0dfbd

def window (x h : Bool) := evolve (beforeWindow x h) 1

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

theorem zero_zero : agree 75 (evolve (packed false false) 17968) (beforeWindow false false) = true :=
  by decide +kernel

theorem zero_one : agree 75 (evolve (packed false true) 17968) (beforeWindow false true) = true :=
  by decide +kernel

theorem one_zero : agree 75 (evolve (packed true false) 17968) (beforeWindow true false) = true :=
  by decide +kernel

theorem one_one : agree 75 (evolve (packed true true) 17968) (beforeWindow true true) = true :=
  by decide +kernel

end Rule30.Diagonal.Packets.Mini.Contact
