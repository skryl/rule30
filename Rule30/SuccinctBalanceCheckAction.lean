import Rule30.SuccinctBalanceCheckCircuit

/-! On one orbit, the first charge contact selects a different operation on an independently running selector. Both outcomes occupy the same raw site at the same tick. -/
namespace Rule30.Succinct.Charge.Check
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
variable {y : Row} {p q a b e u : Bool} {m f : Nat} {w : List Bool}

def contact (m : Nat) := 8192*m+425

theorem neighbor (h : Selector.Holds y p q a b e) : y (-1)=false := by
  have v := h 32
  rw [same,start] at v
  have g : (Selector.code p q a b e).testBit 32=false := by
    cases p <;> cases q <;> cases a <;> cases b <;> cases e <;> decide
  exact v.trans g

theorem atClock (h : Selector.Holds y p q a b e)
    (l : u=false ∨ contact m+f≤total w) (i : Nat) (r : i≤31) :
    right (coupled w y u) (contact m+f) (-2021-↑i)=
      (Drive.walk (Selector.code p q a b e) (426+f)).testBit (31-i) := by
  have g := Drive.Suffix.after (Selector.reset h m) (426+f) (31-i)
  rw [Nat.zero_add,same,←add,show (-33:Int)+↑(31-i:Nat)= -2-↑i by omega] at g
  rw [show (-2021:Int)-↑i= -2-↑i-2019 by omega,history h.beacon (neighbor h) l _ (by omega),
    show 1+(contact m+f)=8192*m+(426+f) by unfold contact;omega]
  exact g

theorem pending (h : Selector.Holds y p q a b e)
    (l : u=false ∨ contact m+23≤total w) :
    right (coupled w y u) (contact m+23) (-2048)=(!a) :=
  (atClock h l 27 (by decide)).trans (checked p q a b e).2

theorem ready (h : Selector.Holds y p q a b e) (l : contact m=total w) :
    Rings.Strip (Ruler.frame (coupled w y true) (contact m)) 2021 (26+2)
      (patch (state p q a b e)) := by
  intro i hi
  change Ruler.frame (coupled w y true) (contact m) (-↑(2021+i:Nat))=_
  rw [patch,pack_bit,decide_eq_true (show i<28 from hi),Bool.true_and,
    show (-↑(2021+i:Nat):Int)= -2021-↑i by omega]
  have z := atClock (u:=true) (m:=m) (w:=w) (f:=0) h (.inr (by omega)) i (by omega)
  unfold right at z
  exact z

theorem strike (h : Selector.Holds y p q a b e)
    (l : contact m=total w) (even : low (w.count true)=false) :
    right (coupled w y true) (contact m+23) (-2048)=(a ^^ Selector.command p q) := by
  have r := (live w (load y)).2.active
  rw [←Ruler.add,←phase,←l,(awake w).1,even] at r
  have v := (ready h l).apply r
  rw [←Ruler.add,show (Rings.Pilot.Route.Runner.Product.Checker.active false).length=5 by decide] at v
  have g := extract (fromStrip (m:=26) v) 18 27 (by decide) _ (checked p q a b e).1
  have d (x : Row) (t : Nat) : Ruler.frame x t=right x t := by unfold right;rfl
  rw [d,←add] at g
  exact g

end Rule30.Succinct.Charge.Check
