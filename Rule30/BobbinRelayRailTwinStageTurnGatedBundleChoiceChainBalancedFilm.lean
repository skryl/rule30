import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLoop

/-!
The balanced input patch is a literal unscaled word surrounded by
the periodic program to the west and zeros to the east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

def inputRow (M : Machine) (G i : Nat) :=
  Flow.row (Flow.input i) (Flow.extent i) (Flow.bias i) 0 (bank M G)

def period (G d : Nat) := 45279*(G*(4*d))

variable {M : Machine} {G : Nat}

theorem west (M : Machine) (G i z : Nat) :
    inputRow M G i (407-↑z)=Flow.film (bank M G) 0 z := by
  rw [inputRow,Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (bank M G) 0)
  omega

theorem literal (M : Machine) (G i q : Nat) (g : q<Flow.extent i) :
    inputRow M G i (↑(Flow.extent i+407 : Nat)-↑q)=Flow.dataWord i q := by
  let r := 22*Flow.length i+10+90
  have h : ∀t<Flow.extent i+130,Flow.input i (Chain.seed (bank M G 0+1)) t=
      RingScan.passes (Reread.source false false (Flow.length i) 0) (15*r+28) t := fun _ v => if_pos v
  have e : 28+15*Flow.bias i=(15*r+28)+15*(132*Flow.length i+534-i) := by
    unfold r Flow.bias Flow.length
    omega
  rw [inputRow,Flow.row,Double.config,RingScan.row,if_neg (by omega),
    show (-(↑(Flow.extent i+407 : Nat)-↑q-↑(Flow.extent i+407 : Nat)) : Int).toNat=q by omega,
    Flow.ready,Flow.page,Rec.concat,if_pos g,Flow.head,through h _ _ (by omega),e,steps_add,cancel]
  rfl

theorem east (M : Machine) (G i : Nat) (z : Int) (g : ↑(12186+2932*Flow.length i : Nat)<z) :
    inputRow M G i z=false := by
  rw [inputRow,Flow.row,Double.config,RingScan.blank _ _ (by unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

theorem exterior (h : Room M G) (i : Nat) :
    let y := inputRow M G i
    let p := period G M.d
    0<p ∧ (∀k,y (407-↑(p+k : Nat))=y (407-↑k)) ∧
      (∀z>↑(12186+2932*Flow.length i:Nat), y z=false) := by
  refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos (positive h) (Nat.mul_pos (by decide) M.pos)),
    ?_,east M G i⟩
  intro k
  rw [west,west]
  exact periodic h k

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
