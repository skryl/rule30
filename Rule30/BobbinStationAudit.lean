import Rule30.BobbinStationHome

/-!
An exact 29,403-tick all-cell check, followed in the calling module
by permanent silence from the advancing alternating stripe. The
remaining-step counter is 23,146 at absolute tick 6,256.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def audit (a : Nat) (b : Bool) : Nat → Bool
  | 0 => true
  | n+1 =>
    (alert a == (b && decide (n=23146))) && audit (forward a) b n

private theorem a00 : audit (word false false) false 29403=true := by decide +kernel
private theorem a10 : audit (word true false) false 29403=true := by decide +kernel
private theorem a01 : audit (word false true) false 29403=true := by decide +kernel
private theorem a11 : audit (word true true) true 29403=true := by decide +kernel

theorem checked (p q : Bool) : audit (word p q) (p && q) 29403=true := by
  cases p <;> cases q
  · exact a00
  · exact a01
  · exact a10
  · exact a11

end Rule30.Quad.Command.BobbinStation.Home
