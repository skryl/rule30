import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchFar

/-!
Two independent positive bits more than a thousand sites to the
east reach consecutive operations of the unmodified latch. The
first result controls how the second input is used.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 32000000

def launch (d e : Bool) := join 1 1079 805041854 (join 1 5 d.toNat e.toNat)

theorem active (d e : Bool) : armed (launch d e) := by
  unfold armed Band.Holds
  cases d <;> cases e <;> decide +kernel

theorem single (x : Bool) (n : Nat) : x.toNat.testBit n=if n=0 then x else false := by
  by_cases z : n=0
  · subst n
    cases x <;> decide +kernel
  rw [if_neg z,Nat.testBit_lt_two_pow (show x.toNat<2^n from
      Nat.lt_of_le_of_lt (by cases x <;> decide : x.toNat≤1)
      (by have h := Nat.lt_two_pow_self (n:=n);omega))]

theorem projection (d e : Bool) (i : Int) :
    row (launch d e) i=if i=1079 then d else if i=1084 then e else row (launch false false) i := by
  by_cases l : i<0
  · rw [if_neg (by omega),if_neg (by omega)]
    simp only [row,Loop.row,Loop.boot,Loop.launch,if_pos l]
  have g (d e : Bool) : row (launch d e) i=(launch d e).testBit i.toNat := by
    have a := Loop.lands (Loop.ring code) 0 (launch d e) i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega] at a
    exact a
  rw [g,g,launch,launch]
  by_cases a : i<1079
  · rw [if_neg (by omega),if_neg (by omega),fixPrefix _ _ _ i.toNat (by omega),
      fixPrefix _ _ _ i.toNat (by omega)]
  rw [suffix 1079 _ _ _ (by omega),suffix 1079 _ _ _ (by omega)]
  by_cases b : i<1084
  · rw [fixPrefix _ _ _ _ (by omega),fixPrefix _ _ _ _ (by omega),single,single,
      if_neg (show ¬i=1084 by omega)]
    by_cases z : i=1079
    · rw [if_pos z,if_pos (by omega)]
    rw [if_neg z,if_neg (by omega),if_neg (by omega)]
  rw [if_neg (show ¬i=1079 by omega),suffix _ _ _ _ (by omega),
    suffix _ _ _ _ (by omega),single,single]
  by_cases z : i=1084
  · rw [if_pos z,if_pos (by omega)]
  rw [if_neg z,if_neg (by omega),if_neg (by omega)]

theorem prior (d e : Bool) : ∀k : Fin 46,
    triple (sample (register (launch d e) k.val))=
    triple (sample (register (launch false false) k.val)) := by
  cases d <;> cases e <;> decide +kernel

theorem quiet (d e : Bool) (k : Nat) (h : k<46) :
    signals (launch d e) k=signals (launch false false) k := by
  rw [mirror,mirror]
  exact prior d e ⟨k,h⟩

def inputs (w k : Nat) := ((signals w k).1, ((signals w k).2.1 || (signals w k).2.2))

theorem arrives (d e : Bool) :
    inputs (launch d e) 46=(false, !d) ∧
    inputs (launch d e) 47=(!d,!e) := by
  simp only [inputs,mirror,triple]
  cases d <;> cases e <;> decide +kernel

theorem use (d e : Bool) :
    pin (launch d e) (16*46+8) 5= !d ∧ pin (launch d e) (16*47) 3= !d ∧
    pin (launch d e) (16*47+8) 5=(d && !e) ∧
    pin (launch d e) (16*48) 3=(d && !e) := by
  have f := arrives d e
  simp only [inputs,signals,Prod.mk.injEq] at f
  have a := autonomous (active d e) 46
  have b := autonomous (active d e) 47
  have r : pin (launch d e) (16*46+8) 5= !d := by
    rw [a.2.1,action,f.1.1,f.1.2,Bool.not_false,Bool.true_and]
  have s : pin (launch d e) (16*47+8) 5=(d && !e) := by
    rw [b.2.1,action,f.2.1,f.2.2,Bool.not_not]
  exact ⟨r,a.2.2.trans r,s,b.2.2.trans s⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
