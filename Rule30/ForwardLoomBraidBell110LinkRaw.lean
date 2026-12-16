import Rule30.ForwardLoomBraidBell110LinkNumbers

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Packet (evolve)
open Plan.Packed (join)

set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 90000

def bits (a : Bool) := (0x1ae871ea6a1 ^^^ (a.toNat<<<32)) <<< 13
def init (v : Nat) := join 1 1874 beginRow (join 1 9 256 v)
def launch (v : Nat) := join 1 8226 plate (evolve (init v) 1005 >>> 60)
def upper (v : Nat) := evolve (launch v) 9050
def reset (v : Nat) := evolve (join 1 30 prior v) 24

theorem leg1OK : ∀a : Bool,agree 10089 (upper (bits a)) (leg1 a)=true := by decide +kernel
theorem resetOK : ∀a : Bool,agree 10071 (reset (leg1 a)) (half a)=true := by decide +kernel
theorem leg2OK : ∀a : Bool,agree 10 (upper (half a)) (leg2 a)=true := by decide +kernel
theorem earlyOK : ∀a : Bool,agree 18 (evolve (launch (half a)) 9046) (inter a)=true := by
  decide +kernel

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
