import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchDual

/-!
The same two remotely generated operands yield a serial half adder.
The carry and sum use distinct observation dates on one orbit. The
next register boundary holds the complement of the sum.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
set_option Elab.async false
set_option maxRecDepth 56000
set_option maxHeartbeats 36000000

theorem observation (d e : Bool) (k : Nat) :
    pin (launch d e) (16*k) 3=(register (launch d e) k).testBit 3 := by
  rw [field,boundary]

theorem halfAdder (d e : Bool) :
    pin (launch d e) (16*49) 3=(d && e) ∧
    pin (launch d e) (16*52) 3=(d ^^ e) ∧
    pin (launch d e) (16*53) 3= !(d ^^ e) := by
  simp only [observation]
  cases d <;> cases e <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
