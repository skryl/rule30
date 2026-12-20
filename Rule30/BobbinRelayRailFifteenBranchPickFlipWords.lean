import Rule30.BobbinRelayRailFifteenBranchPickFlip

/-! The same readout plate for both possible stored bits. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000

def bits := 0x18813532899f280f503117c2a4b8ec18545c7830a8b8ff94ed2c469b68f767926c22e3b061525c7fca769628d36d1eecf293d5b6797bb7dc3a1120931469a9944cf9407ab7105805261df
def panel : Tape := bits.testBit
def stock : Tape := fill cold panel

theorem cycle : walk pulse panel 594=cold::pulse15.take 14 ∧
    ∀ j : Fin 594,fillTrace pulse panel j.val=panel j.val := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
