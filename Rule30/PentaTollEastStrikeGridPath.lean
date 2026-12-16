import Rule30.PentaTollEastStrikePortInstall

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! Two runs of ordinary Strike instructions separate a
variable pulse from a fixed check pulse and the next pickup. -/

def early : List Strike.Cmd :=
  [(1,0),(1,0),(0,0),(0,0),(1,0),(6,0),(0,0),(2,0)]
def late : List Strike.Cmd :=
  [(1,36),(1,21)] ++ List.replicate 17 (1,0) ++
    [(0,0),(0,0),(0,0),(0,0),(0,0),(6,0)]

set_option maxRecDepth 5000 in
theorem lengths : Strike.elapsed early=98296 ∧ Strike.elapsed late=311336 :=
  by decide +kernel

set_option maxRecDepth 5000 in
theorem merge (b : Bool) : Strike.execute early (Strike.startPhase 0 b)=2 :=
  by decide +revert +kernel

set_option maxRecDepth 5000 in
theorem arrive : Strike.execute late (Strike.startPhase 0 true)=2 :=
  by decide +kernel

def target (y : Row) := Strike.control 36 (spins 34) y
def primary (y : Row) := Holly.batch StrikePort.lead (target y)
def marker (y : Row) := Holly.load (spins 7) (target y)
def path (y : Row) := primary (Strike.pack early (marker (Strike.pack late y)))

end Rule30.Penta.Toll.East.StrikeGrid
