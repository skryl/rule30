import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnSend

/-!
The controller is restored. Its first ordinary gate selects the changed carry using a retained operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def resident (u v b : Bool) :=
  b.toNat + 2*(!(u && v)).toNat + 8*(!v).toNat + 16*(!u).toNat + 32*(u && !v).toNat

theorem remaining : ∀u v z : Bool,
    evolve (stripWord u v z) 8%64=resident u v ((u && v) ^^ z) := by
  decide +kernel

theorem collected (u v z : Bool) :
    word (Rule30.run (initial u v z) 5720) (-715) 6=resident u v ((u && v) ^^ z) := by
  rw [←remaining]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 64=2^6 from rfl,Nat.testBit_mod_two_pow,word,pack_bit]
  by_cases l : i<6
  · rw [decide_eq_true l,Bool.true_and,Bool.true_and]
    have g := corner u v z 8 i (by omega)
    rw [show (-723:Int)+↑i+↑(8:Nat)= -715+↑i by omega] at g
    exact g
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

theorem branch : ∀u v b : Bool,
    gate (resident u v b)=(b && v) ∧
    (resident u v b).testBit 0=b ∧
    (resident u v b).testBit 3= !v := by
  decide +kernel

theorem restored (u v z : Bool) : Wall (Rule30.run (initial u v z) 5720) (-715) := by
  have h := (terminal (program u z) (operand v)).1
  rw [programCount] at h
  exact h

theorem readAgain (u v z : Bool) :
    let x := initial u v z
    let y := Rule30.run x 5720
    y (-712)= !v ∧
    Rule30.run x 5728 (-716)=(y (-715) && !y (-712)) ∧
    Rule30.run x 5728 (-716)=((u ^^ z) && v) := by
  have b := branch u v ((u && v) ^^ z)
  have a := takeWord (Rule30.run (initial u v z) 5720) (-715) 6 3 (by decide)
  rw [collected,b.2.2,show (-715:Int)+↑(3:Nat)= -712 by decide] at a
  have c := (near (restored u v z)).1
  rw [collected,b.1,←Rule30.run_add] at c
  have q : Rule30.run (initial u v z) 5728 (-716)=(((u && v) ^^ z) && v) := c
  dsimp only
  rw [q,carry,←a]
  cases u <;> cases v <;> cases z <;> decide

/-- All four input pairs of the post-release ordinary gate
occur with the other four inputs held fixed. -/
theorem independent : ∀v z : Bool,
    resident false v z=18+8*(!v).toNat+z.toNat := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
