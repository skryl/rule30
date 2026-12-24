import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedCounter

/-!
The period and literal finite input patch of the charged encoding.
The patch has no dependence on the punches of the program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

variable {M : Machine} {G : Nat}

theorem west (M : Machine) (G i z : Nat) :
    loaded M G i (407-↑z)=Flow.film (stock M G) 0 z := by
  rw [loaded,Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (stock M G) 0)
  omega

theorem literal (M : Machine) (G i q : Nat) (g : q<Flow.extent (factor G*i)) :
    loaded M G i (↑(Flow.extent (factor G*i)+407 : Nat)-↑q)=Flow.dataWord (factor G*i) q := by
  let r := 22*Flow.length (factor G*i)+10+90
  have h : ∀t<Flow.extent (factor G*i)+130,Flow.input (factor G*i) (Chain.seed (stock M G 0+1)) t=
      RingScan.passes (Reread.source false false (Flow.length (factor G*i)) 0) (15*r+28) t := fun _ v => if_pos v
  have e : 28+15*Flow.bias (factor G*i)=(15*r+28)+15*(132*Flow.length (factor G*i)+534-(factor G*i)) := by
    unfold r Flow.bias Flow.length
    omega
  rw [loaded,Flow.row,Double.config,RingScan.row,if_neg (by omega),
    show (-(↑(Flow.extent (factor G*i)+407 : Nat)-↑q-↑(Flow.extent (factor G*i)+407 : Nat)) : Int).toNat=q by omega,
    Flow.ready,Flow.page,Rec.concat,if_pos g,Flow.head,through h _ _ (by omega),e,steps_add,cancel]
  rfl

theorem east (M : Machine) (G i : Nat) (z : Int) (g : ↑(12186+2932*Flow.length (factor G*i) : Nat)<z) :
    loaded M G i z=false := by
  rw [loaded,Flow.row,Double.config,RingScan.blank _ _ (by unfold Flow.extent Reread.depthAt last Stage.ray;omega)]

theorem exterior (h : Fits M G) (i : Nat) :
    let y := loaded M G i
    let p := Tag.Return.period G (2*M.d)
    0<p ∧ (∀k,y (407-↑(p+k : Nat))=y (407-↑k)) ∧
      (∀z>↑(12186+2932*Flow.length (factor G*i):Nat), y z=false) := by
  refine ⟨Tag.Return.existsPeriod (room h) (width M),?_,east M G i⟩
  intro k
  rw [west,west]
  exact Tag.Return.periodic (room h) (width M) k

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
