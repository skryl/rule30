import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturn

/-!
The eastern operand changes one initial cell. The western instruction creates just one different cell on the complete eighth row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def tail (z : Bool) := List.replicate 712 (first false) ++ [first true, finalOp z]

set_option exponentiation.threshold 1024 in
theorem apart (u z : Bool) (i : Int) :
    initial u true z i=
      if i=1024 then !initial u false z i else initial u false z i := by
  by_cases a : i<0
  · rw [if_neg (by omega)]
    simp only [initial,launchWord,load,if_pos a]
  rw [initial,initial,launchWord,launchWord,load,load,if_neg a,if_neg a]
  exact single 1024 i

theorem programHead (u z : Bool) : program u z=first u::tail z := by
  simp [program,train,tail]

theorem opened (u v z : Bool) : Ready (initial u v z) 0 (first u::tail z) := by
  rw [←programHead]
  exact ready _ _

theorem low (u v z : Bool) :
    Rule30.run (initial u v z) 8 (-1)=u := by
  have g := pulse (opened u v z)
  have h : East (initial u v z) 0 (operand v) := launchData _ _
  rw [strip h] at g
  refine g.trans ?_
  cases u <;> cases v <;> decide +kernel

theorem oneCell (v z : Bool) (i : Int) (a : i≠ -1) :
    Rule30.run (initial false v z) 8 i=Rule30.run (initial true v z) 8 i := by
  by_cases l : i< -1
  · have q : i=0-1-1-↑(-2-i).toNat := by omega
    rw [q,consume (opened false v z) _,consume (opened true v z) _]
  have e : ∀j≥(0:Int),initial false v z j=initial true v z j := by
    intro j b
    simp only [initial,launchWord,load,if_neg (show ¬j<0 by omega)]
  have p := exclusive (opened false v z) (opened true v z) e
  exact p.2 _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
