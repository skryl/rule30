import Rule30.CouplerStripeSelectBankRelayProgram

/-! A physical path from the sender to D. On the exact
characteristic, arbitrary changes to the launch row up to and
including the sender leave the prior memory fixed. D receives the
sender through the indicated XOR mask. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank

def correction (z m r : Bool) := if m then z ^^ r else !z

def Direct (x : Row) (i j u d : Nat) (r z m : Bool) :=
  Rail.mask (ray x u) i (d+3)=correction z m r ∧
    ∀y : Row, Rail.east y (ray x u) i →
      memory y j (d+1)=memory x j (u+d+1) ∧
        ray y (d+3) (↑j+4)=(y i ^^ correction z m r)

theorem corrected (q r z m : Bool) :
    (result m (q ^^ z) r).2=(q ^^ correction z m r) := by
  decide +revert +kernel

variable {x : Row} {i j u d : Nat} {q r z m : Bool}

theorem flight (a : Write x i j u d q r z m) (e : j=i+2*d+2) :
    Direct x i j u d r z m := by
  have f : (↑j:Int)+4=Rail.travel i (d+3) := by unfold Rail.travel;omega
  have b : ray x u i=q := a.values.1
  have w : ray x (u+d+3) (↑j+4)=(q ^^ correction z m r) :=
    (congrArg Prod.snd a.pair).trans (corrected _ _ _ _)
  rw [Nat.add_assoc,Carrier.add,f,Rail.path,b] at w
  have c := Bool.xor_right_inj.mp w
  refine ⟨c,fun y k => ?_⟩
  have g (n : Int) (l : ↑j+3≤n) : ray y (d+2) n=ray x (u+d+2) n := by
    rw [Nat.add_assoc,Carrier.add x]
    exact Rail.shadow k (d+2) n (by unfold Rail.travel;omega)
  refine ⟨Prod.ext (g _ (by omega)) (g _ (by omega)),?_⟩
  rw [f,Rail.path,Rail.unchanged k,c]

theorem masked (a : Write x i j u d q r z m) (e : j=i+2*d+2) :
    Rail.mask (ray x u) i d=z ∧ Direct x i j u d r z m := by
  have h := a.values
  have f : (↑j:Int)-2=Rail.travel i d := by unfold Rail.travel;omega
  have b : ray x u i=q := h.1
  have w : ray x (u+d) (↑j-2)=(q ^^ z) := h.2.2
  rw [Carrier.add,f,Rail.path,b] at w
  exact ⟨Bool.xor_right_inj.mp w,flight a e⟩

end Rule30.WriteChain.Select.Bank.Relay
