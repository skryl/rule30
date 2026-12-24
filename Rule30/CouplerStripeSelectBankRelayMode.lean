import Rule30.CouplerStripeSelectBankRead
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTrain

/-! At a tap, the last 01 marker is a mode bit. For either mode a
new control pulse and the old tap determine both records after three
ticks. The two-input operation is XOR in one mode and an AND with
an inverted operand in the other. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

abbrev feed := Strip.Head.Train.Compare.Order.Bridge.Bank.source

def mode (x : Row) (j u : Nat) :=
  decide (memory x j (u+1)=(false,true))

def result (m p r : Bool) : Bool × Bool :=
  if m then (p ^^ r,p ^^ r) else (p && !r,!p)

variable {x : Row} {j s h u : Nat}

theorem marker : mode x j u=true ↔ flag x j (u+1) := by
  simp [mode,flag]

theorem modeStep (g : Source x s j h) (l : s≤u) :
    mode x j (u+1)=(!mode x j u && !feed x u j) := by
  apply Bool.eq_iff_iff.mpr
  rw [marker,feedback g l,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true']
  simp [←marker,feed,Strip.Head.Train.Compare.Order.Bridge.Bank.source]

theorem before (g : Source x s j h) (l : s≤u) :
    (mode x j u=true → memory x j (u+1)=(false,true)) ∧
    (mode x j u=false → (memory x j (u+1)).1=ray x u j ∧
      (ray x u j=false → (memory x j (u+1)).2=false)) := by
  refine ⟨marker.mp,fun e => ?_⟩
  have a : ¬flag x j (u+1) := fun v => Bool.false_ne_true (e.symm.trans (marker.mpr v))
  have b := track g l a
  refine ⟨b,fun v => ?_⟩
  cases c : (memory x j (u+1)).2
  · rfl
  exact False.elim (a (Prod.ext (b.trans v) c))

theorem gate (z : Bool × Bool) (b p r : Bool)
    (a : b=true → z=(false,true))
    (c : b=false → z.1=r ∧ (r=false → z.2=false)) :
    step z (p ^^ r)=result b p r := by
  rcases z with ⟨f,g⟩
  decide +revert +kernel

theorem operation (g : Source x s j h) (l : s≤u) :
    memory x j (u+2)=result (mode x j u) (feed x u j) (ray x u j) := by
  obtain ⟨a,c⟩ := before g l
  rw [show u+2=u+1+1 by omega,update g (by omega),address,Carrier.advance,
    g.zero _ l,localRule,Bool.false_or]
  exact gate _ _ _ _ a c

theorem records (g : Source x s j h) (l : s≤u) (e : ray x u j=false) :
    Visit x j (u+1) (feed x u j) (mode x j u) := by
  obtain ⟨a,c⟩ := before g l
  apply attempt g (by omega)
  constructor
  · rw [address,Carrier.advance,g.zero _ l,e,localRule]
    simp [feed, Strip.Head.Train.Compare.Order.Bridge.Bank.source]
  cases b : mode x j u
  · exact Prod.ext ((c b).1.trans e) ((c b).2 e)
  exact a b

end Rule30.WriteChain.Select.Bank.Relay
