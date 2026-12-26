import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchTable

/-!
A third positive literal at site 2218 acts in a later visit of the
same fixed controller. The old two operands have already entered the
gate on consecutive visits and have given both bits of the half adder.
All three data sites are independently variable on the full launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000

def launch (d e f : Bool) := join 1 2218 (Dual.launch d e) f.toNat

theorem active (d e f : Bool) : armed (launch d e f) := by
  unfold armed Band.Holds
  cases d <;> cases e <;> cases f <;> decide +kernel

theorem projection (d e f : Bool) (i : Int) :
    row (launch d e f) i=
      if i=1079 then d else if i=1084 then e else if i=2218 then f
      else row (launch false false false) i := by
  by_cases l : i<0
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [row,Loop.row,Loop.boot,Loop.launch,if_pos l]
  have g (w : Nat) : row w i=w.testBit i.toNat := by
    have a := Loop.lands (Loop.ring code) 0 w i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega] at a
    exact a
  rw [g,g,launch,launch]
  by_cases a : i<2218
  · rw [if_neg (show ¬i=2218 by omega),fixPrefix 2218 _ _ i.toNat (by omega),
      fixPrefix 2218 _ _ i.toNat (by omega),←g,←g]
    exact Dual.projection d e i
  rw [if_neg (show ¬i=1079 by omega),if_neg (show ¬i=1084 by omega),
    suffix 2218 _ _ _ (by omega),suffix 2218 _ _ _ (by omega),Dual.single,Dual.single]
  by_cases z : i=2218
  · rw [if_pos z,if_pos (by omega)]
  rw [if_neg z,if_neg (by omega),if_neg (by omega)]

/-- The program never branches. Its eastern inputs do. -/
theorem readings (d e f : Bool) :
    let w := launch d e f
    Dual.inputs w 46=(false,!d) ∧ Dual.inputs w 47=(!d,!e) ∧
    (signals w 49).1=(d && e) ∧ (signals w 52).1=(d ^^ e) ∧
    signals w 141=(!(d && e),d && e && !f,d && !e && f) := by
  simp only [Dual.inputs,mirror,triple]
  cases d <;> cases e <;> cases f <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
