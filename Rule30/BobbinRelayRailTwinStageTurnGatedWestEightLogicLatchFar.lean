import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchVisit

/-!
A single positive site 1165 cells east of the initial contact
changes a generated pin at operation 46. The two launches agree
on all three sampled inputs at every earlier operation. At the next
operation both generated pins agree again, isolating the returning
register value among the three inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Far
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 32000000

def launch (d : Bool) := join 1 1165 805041854 d.toNat

theorem active (d : Bool) : armed (launch d) := by
  unfold armed Band.Holds
  cases d <;> decide +kernel

theorem projection (d : Bool) (i : Int) :
    row (launch d) i=if i=1165 then d else row (launch false) i := by
  by_cases l : i<0
  · rw [if_neg (by omega)]
    simp only [row,Loop.row,Loop.boot,Loop.launch,if_pos l]
  have g (d : Bool) : row (launch d) i=(launch d).testBit i.toNat := by
    have a := Loop.lands (Loop.ring code) 0 (launch d) i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega] at a
    exact a
  rw [g,g,launch,launch]
  by_cases e : i<1165
  · rw [if_neg (by omega),fixPrefix _ _ _ i.toNat (by omega),
      fixPrefix _ _ _ i.toNat (by omega)]
  rw [suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]
  by_cases z : i=1165
  · subst i
    cases d <;> decide +kernel
  rw [if_neg z,Nat.testBit_lt_two_pow (show d.toNat<2^(i.toNat-1165) from
      Nat.lt_of_le_of_lt (by cases d <;> decide : d.toNat≤1)
      (by have h := Nat.lt_two_pow_self (n:=i.toNat-1165);omega))]
  simp

theorem prior : ∀k : Fin 46,
    triple (sample (register (launch false) k.val))=
    triple (sample (register (launch true) k.val)) := by decide +kernel

theorem quiet (k : Nat) (h : k<46) :
    signals (launch false) k=signals (launch true) k := by
  rw [mirror,mirror]
  exact prior ⟨k,h⟩

theorem arrives (d : Bool) :
    signals (launch d) 46=(false,!d,false) ∧
    signals (launch d) 47=(!d,false,true) := by
  rw [mirror,mirror]
  cases d <;> decide +kernel

theorem returning (d : Bool) :
    pin (launch d) (16*46+8) 5= !d ∧ pin (launch d) (16*47) 3= !d ∧
    pin (launch d) (16*47+8) 5=d ∧ pin (launch d) (16*48) 3=d := by
  have f := arrives d
  simp only [signals,Prod.mk.injEq] at f
  have a := autonomous (active d) 46
  have b := autonomous (active d) 47
  have r : pin (launch d) (16*46+8) 5= !d := by
    rw [a.2.1,action,f.1.1,f.1.2.1,f.1.2.2]
    cases d <;> rfl
  have s : pin (launch d) (16*47+8) 5=d := by
    rw [b.2.1,action,f.2.1,f.2.2.1,f.2.2.2]
    cases d <;> rfl
  exact ⟨r,a.2.2.trans r,s,b.2.2.trans s⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Far
