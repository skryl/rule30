import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnCone

/-!
The actual adjacent operands produce carry, a directed difference, sum, directed difference and sum.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pair (u v : Bool) : Nat → Bool
  | 0 => true
  | 2 | 5 | 6 => !u
  | _ => !v

def result (u v : Bool) : Nat → Bool
  | 0 => u && v
  | 2 | 4 => u ^^ v
  | _ => !u && v

theorem pinsTable : ∀u v z : Bool,∀i : Fin 7,
    (evolve (stripWord u v z) 2).testBit (8+i.val)=pair u v i.val := by
  decide +kernel

theorem meeting (u v z : Bool) (i : Nat) (l : i<7) :
    Rule30.run (initial u v z) 5714 (-713+↑i)=pair u v i := by
  have a := corner u v z 2 (8+i) (by omega)
  rw [show (-723:Int)+↑(8+i:Nat)+↑(2:Nat)= -713+↑i by omega] at a
  exact a.trans (pinsTable u v z ⟨i,l⟩)

theorem gateTable : ∀u v : Bool,∀i : Fin 5,
    localRule (pair u v i.val) (pair u v (i.val+1)) (pair u v (i.val+2))=result u v i.val := by
  decide +kernel

theorem adder (u v z : Bool) (i : Nat) (l : i<5) :
    Rule30.run (initial u v z) 5715 (-712+↑i)=result u v i := by
  change Rule30.step (Rule30.run (initial u v z) 5714) _=_
  rw [Rule30.step,show (-712:Int)+↑i-1= -713+↑i by omega,
    show (-712:Int)+↑i+1= -713+↑(i+2:Nat) by omega,
    show (-712:Int)+↑i= -713+↑(i+1:Nat) by omega,meeting _ _ _ _ (by omega),
    meeting _ _ _ _ (by omega),meeting _ _ _ _ (by omega)]
  exact gateTable u v ⟨i,l⟩

theorem halfAdder (u v z : Bool) :
    let y := Rule30.run (initial u v z) 5715
    y (-712)=(u && v) ∧ y (-710)=(u ^^ v) ∧ y (-708)=(u ^^ v) :=
  ⟨adder u v z 0 (by decide),adder u v z 2 (by decide),adder u v z 4 (by decide)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
