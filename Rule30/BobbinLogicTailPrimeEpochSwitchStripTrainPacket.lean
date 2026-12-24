import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRoute

/-! In the frame moving east at unit speed the right edge of a
transmitting register is the three-bit signal S11. It can cross an
arbitrary number of carrier units and write into another register.
The receiver keeps executing its own program until the collision. -/
namespace Rule30.WriteChain.Strip.Head.Train

def march (v : Word) := (forward v 8).drop 8

def signal (s : Bool) (v : Word) := s::true::true::v

def path (v : Word) : Nat → Word
  | 0 => v
  | n+1 => march (path v n)

def encoded (s e d : Bool) : Word := [s ^^ e,false,e && d,!e && d]

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem base : ∀s : Bool,
    allTails 4 (fun w => same (signal s (unit++w)) 8 8 (signal s []))=true := by
  decide +kernel

theorem receive : ∀s e d : Bool,
    allTails 4 (fun w =>
      same (signal s (register e d++w)) 8 8 [s ^^ e,false])=true := by
  decide +kernel

end Rule30.WriteChain.Strip.Head.Train
