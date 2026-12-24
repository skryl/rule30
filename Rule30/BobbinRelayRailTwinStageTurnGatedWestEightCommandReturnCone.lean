import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnInputs

/-!
An explicit 25-bit cone covers every cell used by the decoder at the meeting.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def stripWord (u v z : Bool) := join 1 9 (token (finalOp z)) (literal u v)

theorem arrived (u v z : Bool) :
    Ready (beforeGate u v z) (-714) [finalOp z] ∧
    East (beforeGate u v z) (-714) (compute (train u) (operand v)) := by
  have q := before (train u) [finalOp z] (operand v)
  dsimp only at q
  rw [trainCount] at q
  exact q

theorem packed (u v z : Bool) (i : Nat) (a : i<25) :
    (stripWord u v z).testBit i=beforeGate u v z (-723+↑i) := by
  have q := area (arrived u v z).1 (arrived u v z).2 i
  rw [show (-723:Int)= -714-9 by decide,←q,stripWord,←table]
  let w := compute (train u) (operand v)
  let c := token (finalOp z)
  by_cases b : i<9
  · have r := join_left (L:=1) (j:=0) (x:=c) (y:=w) (by decide) b
    have s := join_left (L:=1) (j:=0) (x:=c) (y:=w%65536) (by decide) b
    simp only [bit,Nat.one_mul,Nat.add_zero] at r s
    exact s.trans r.symm
  have r := join_right (L:=1) (j:=0) (x:=c) (y:=w) (show 9≤i by omega)
  have s := join_right (L:=1) (j:=0) (x:=c) (y:=w%65536) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at r s
  rw [show 65536=2^16 from rfl,Nat.testBit_mod_two_pow,
    decide_eq_true (show i-9<16 by omega),Bool.true_and] at s
  exact s.trans r.symm

theorem corner (u v z : Bool) (t i : Nat) (l : i+2*t<25) :
    Rule30.run (initial u v z) (5712+t) (-723+↑i+↑t)=
      (evolve (stripWord u v z) t).testBit i := by
  rw [Rule30.run_add]
  exact (clock _ _ _ _ (packed u v z) t i l).symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
