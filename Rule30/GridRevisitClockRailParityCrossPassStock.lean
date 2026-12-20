import Rule30.GridRevisitClockRailParityCross

/-!
Adding more copies of the 42-ray pulse record extends the usable
rear trailer. The current clock gains one way and the opposite
clock gains the other. This permits recovery of both endpoints.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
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


def stock : Nat := 0x469ada588d37f4b11a6bfa588d37f4b1469bfa5961901eaecf2f76fb8760c292e3fe53b4b11a6da3dd9e407aea6f06161aed09ada58a34d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df
def source := digits "212121021202021"
def trail := digits "212121021202000212121212121212221022121212121"
def pastGate := digits "00212121212121212221022121212121"
def early := digits "2121210212020212121210212020212121210212020212121210212020212121210212020212121210212020"

theorem fixed : Steady pulse source stock 772 :=
  steady (by decide +kernel) (by decide +kernel)

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
