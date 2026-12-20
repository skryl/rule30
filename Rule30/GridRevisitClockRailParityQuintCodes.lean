import Rule30.GridRevisitClockRailParity

/-!
Adapters between the two parity markers and ten digit markers.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Quint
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

open Proof (clocks unpack)

/- Use the same packed steps as the arithmetic certificates, now
with room for up to thirteen trits in each outgoing marker. -/
def node (v : Nat) : Path :=
  ⟨v%32,v/32%32,clocks[v/1024%32]?.getD [],unpack 13 (v/32768)⟩

def route : Nat → Nat → Forward.Track
  | 0,_ => []
  | k+1,v => node (v%2^40)::route k (v >>> 40)

def openBits := 0x171e0c2930efe15171e0c2a4c3bf8545c760c2a4b8d40dfd2c409afe96586407adb3c80f5c3e527ab87ca4f5767901eba9bc18525c760c2a2e3c18525c760
def openClock := digits "212121210212020"
def shutBits := 0xe844824c409a9944cf9407ab7105805261df
def shutClock := digits "212020212121210"

end Rule30.Grid.Revisit.ClockRail.Parity.Quint
