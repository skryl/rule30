import Rule30.BobbinRelayRailFifteenBranchPick

/-! The generated plate, its common suffix and the pulse restoration check. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def tailWord := 0x77f0b0d7684d7f4b00ef13d5b679407abb3c80f5c3e527abb3ca4f503117c2a2e3fe53b4b00ef13d5b882c029
def bits (b : Bool) := (tailWord <<< 19) ||| (if b then 0x171df else 0x171e0)
def panel (b : Bool) : Tape := (bits b).testBit
def stock : Tape := Rec.concat start 19 (fill cold tailWord.testBit)

def digits (s : String) : Trace := s.toList.map fun c =>
  if c='0' then cold else if c='1' then warm else hot

theorem literal (b : Bool) :
    (∀ j : Fin 19,panel b j.val=plate b j.val) ∧
    (∀ j : Fin 358,panel b (19+j.val)=tailWord.testBit j.val) := by
  cases b <;> decide +kernel

theorem cycle (b : Bool) : walk pulse (panel b) 377=pulse15 ∧
    ∀ j : Fin 377,fillTrace pulse (panel b) j.val=panel b j.val := by
  cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
