import Rule30.GridRevisitClockRailParityCross

/-!
Adding more copies of the 42-ray pulse record extends the usable
rear trailer. The current clock gains one way and the opposite
clock gains the other. This permits recovery of both endpoints.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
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


def stock : Nat := 0xbfa588d37f4c51a6fe9628d37f4c51a6bfa633bf1feb6cf203d40c45f0a930ec18517911a6fe96586407adc416014971ff29da588d35fd2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df
def source := digits "121021202021212"
def trail := digits "12102120200021212121212121222102212121212100202"
def pastGate := digits "0021212121212121222102212121212100202"
def early := digits "1210212020212121210212020212121210212020212121210212020212121210212020212121210212020212121210212020"

theorem fixed : Steady pulse source stock 1024 :=
  steady (by decide +kernel) (by decide +kernel)

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
