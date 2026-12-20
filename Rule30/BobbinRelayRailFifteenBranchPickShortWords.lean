import Rule30.BobbinRelayRailFifteenBranchPickShort

/-! The generated plate, its common suffix and the pulse restoration check. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 160000000
set_option maxRecDepth 16000

def tailWord := 0x3bf8586bb426bfa5807789eaecf24d845c760c2a4b8f06149877f0a930e844824c409a9944cf97bb7dc3b06145e4469afe96586407a8188be15261d830a9
def bits (b : Bool) := (tailWord <<< 19) ||| (if b then 0x171df else 0x171e0)
def panel (b : Bool) : Tape := (bits b).testBit
def stock (p : Tape) : Tape := Rec.concat p 19 (fill cold tailWord.testBit)

theorem literal (b : Bool) :
    (∀ j : Fin 19,panel b j.val=plate b j.val) ∧
    (∀ j : Fin 497,panel b (19+j.val)=tailWord.testBit j.val) := by
  cases b <;> decide +kernel

theorem cycle (b : Bool) : walk pulse (panel b) 516=pulse15 ∧
    ∀ j : Fin 516,fillTrace pulse (panel b) j.val=panel b j.val := by
  cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
