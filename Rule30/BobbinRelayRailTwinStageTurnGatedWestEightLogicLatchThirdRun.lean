import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchThird

/-!
In the same orbit the two earlier operations produce a half adder.
Much later the NAND occupies the register and a third initially
independent cell determines whether the product survives. On the
enabled branch the second generated data pin is zero and the first
one is exactly the complement of that cell.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 4800000

variable (d e f : Bool)

theorem pair :
    let w := launch d e f
    pin w (16*47) 3= !d ∧ pin w (16*48) 3=(d && !e) ∧
    pin w (16*49) 3=(d && e) ∧ pin w (16*52) 3=(d ^^ e) := by
  have g := readings d e f
  simp only [Dual.inputs,signals,Prod.mk.injEq] at g
  have a := autonomous (active d e f) 47
  have b := autonomous (active d e f) 49
  have c := autonomous (active d e f) 52
  exact ⟨a.1.symm.trans g.2.1.1,by
      rw [a.2.2,a.2.1,action,g.2.1.1,g.2.1.2,Bool.not_not],
    b.1.symm.trans g.2.2.1,c.1.symm.trans g.2.2.2.1⟩

theorem branch :
    let w := launch d e f
    pin w (16*141) 3= !(d && e) ∧
    pin w (16*141+6) 0= !(d && e) ∧
    pin w (16*141+6) 8=(d && e && !f) ∧
    pin w (16*141+6) 11=(d && !e && f) := by
  have a := autonomous (active d e f) 141
  have g := (readings d e f).2.2.2.2
  simp only [signals,Prod.mk.injEq] at g
  exact ⟨a.1.symm.trans g.1,g⟩

theorem enabled :
    let w := launch true true f
    pin w (16*141+6) 0=false ∧ pin w (16*141+6) 8= !f ∧ pin w (16*141+6) 11=false := by
  have g := (branch true true f).2
  cases f <;> exact g

theorem masked :
    let w := launch d e f
    pin w (16*141+8) 5=(d && e && !f) ∧ pin w (16*142) 3=(d && e && !f) := by
  have a := autonomous (active d e f) 141
  have g := branch d e f
  have p : pin (launch d e f) (16*141+8) 5=(d && e && !f) := by
    rw [a.2.1,action,g.2.1,g.2.2.1,g.2.2.2]
    cases d <;> cases e <;> cases f <;> rfl
  exact ⟨p,a.2.2.trans p⟩

theorem physical :
    let r := row (launch d e f)
    Rule30.run r 6016 (-749)= !d ∧
    Rule30.run r 6144 (-765)=(d && !e) ∧
    Rule30.run r 6272 (-781)=(d && e) ∧
    Rule30.run r 6656 (-829)=(d ^^ e) ∧
    Rule30.run r 18048 (-2253)= !(d && e) ∧
    Rule30.run r 18096 (-2262)= !(d && e) ∧
    Rule30.run r 18112 (-2259)=(d && e && !f) ∧
    Rule30.run r 18176 (-2269)=(d && e && !f) := by
  have p := pair d e f
  have q := branch d e f
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,q.1,q.2.1,masked d e f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Third
