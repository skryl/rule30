import Rule30.CouplerStripeSelectBankVoteDepthGrowth
import Rule30.CouplerStripeSelectBankVoteDepthSeven

/-! At the write the seventh ray repeats the marker parity.
A high marker then inverts the very same moving payload one
tick later. This removes parity from the final operation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def finish (k : Nat) (a : Bool) := k+3+a.toNat

variable {x : Row} {p a : Bool} {k : Nat}

theorem eastern (h : Loaded x true p true true) :
    Shared 0 x (base p) := by
  intro i l
  rw [show i=↑i.toNat by omega,h]
  exact (Vote.launch p true true i.toNat).symm

theorem halfLine (g : Gap x k a) (s : Shared 0 x (base p)) :
    Shared (spot k a+1) x (base p) := by
  intro i l
  by_cases h : 0≤i
  · exact s _ h
  exact (g.clear i (by omega) (by omega)).trans (origin p i (by omega)).symm

theorem echo (g : Gap x k a) (s : Shared 0 x (base p)) (c : Clear p k) :
    ray x (k+3) 7=a := by
  have m := halfLine g s
  have f := vacant g.size c
  have z := nearSpot k a
  have u := g.size
  cases a
  · have e := m.after (k+3) (-2*↑k+1) (by simp [spot])
    rw [Switch.Register.west,Switch.Register.west,
      show (-2:Int)*↑k+1+2*↑(k+3:Nat)=7 by omega,f] at e
    exact e
  have e := Switch.Register.flip m (k+3)
  rw [Switch.Register.west,Switch.Register.west,
    show spot k true+2*↑(k+3:Nat)=7 by simp [spot];omega,f,g.mark,origin _ _ (by omega)] at e
  simpa using e

theorem corrected (h : Scan x p k a) (s : Shared 0 x (base p)) (c : Clear p k) :
    data (right x (finish k a)) k=(data x k ^^ p) := by
  cases a
  · rw [show finish k false=k+3 from rfl,h.written,result,Bool.xor_false]
  have e := echo h.address s c
  have y : ray x (k+4) 7=Rule30.localRule (ray x (k+3) 5)
      (ray x (k+3) 6) (ray x (k+3) 7) := Carrier.advance x (k+3) 7
  change data (right x (k+4)) k=_
  rw [align,show 2*(↑(4:Nat):Int)-1=7 by decide,y,e,h.emitted,result]
  simp [Rule30.localRule]

end Rule30.WriteChain.Select.Bank.Vote.Depth
