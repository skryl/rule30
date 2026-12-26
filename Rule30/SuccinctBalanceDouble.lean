import Rule30.SuccinctBalanceLoader
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadPeriod

/-! A common address for two independently encoded tables.
The four-charge controller first selects the two entries, then tests
their sum against zero and feeds the result into a further operation. -/
namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 3200
attribute [local irreducible] Rule30.run

theorem copies (w : List Bool) (n : Nat) :
    LampStop.Carrier29.Rim.copies n (w++w)=LampStop.Carrier29.Rim.copies (2*n) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,LampStop.Carrier29.Rim.copies,List.replicate_succ,List.flatten_cons,
      ←LampStop.Carrier29.Rim.copies,ih,LampStop.Carrier29.Rim.copies,
      LampStop.Carrier29.Rim.copies,List.replicate_succ,List.replicate_succ,List.flatten_cons,
      List.flatten_cons,List.append_assoc]

def twice (w : Word) := Word.join w w

theorem pins (w : Word) :
    Route.Runner.Product.Balance.pins (twice w).expand=Quad.pins w.expand := by
  rw [twice,Word.expand,Route.Runner.Product.Balance.pins,List.length_append,copies,Quad.pins,
    show 42*(w.expand.length+w.expand.length)=84*w.expand.length by omega,
    show 28*(w.expand.length+w.expand.length)=56*w.expand.length by omega]

def pair (v u : Word) : Quad.Plan := fun j => (v.bit j,u.bit j)
def plate (d : Bool × Bool) := Wall.supplyAt 0 (Quad.feed (fun _ => d) 0)
def west (v u : Word) (j : Nat) := plate (pair v u (j/29332)) (j%850628)

def raw (v u w : Word) (b : Bool) : Row := fun p =>
  if p≤ -2 then west v u (-p-2).toNat else eastern (twice w) b (p+1).toNat

theorem exactRow (v u w : Word) (b : Bool) :
    raw v u w b=Quad.row (pair v u) w.expand b := by
  funext p
  rw [raw,Quad.row]
  split
  · exact (Quad.rawBit (pair v u) _).symm
  rw [←pins,Route.Runner.Product.Balance.length,Word.length,←eastAt,
    show (-1:Int)+↑(p+1).toNat=p by omega]
  rfl

theorem fixed (v u w : Word) (b : Bool) :
    (∀p : Int,p≤ -2-↑(29332*max v.width u.width:Nat) →
      raw v u w b p=plate (false,false) ((-p-2).toNat%850628)) ∧
    ∀p : Int,19+↑(size (twice w))≤p → raw v u w b p=Wall.eastern 0 p := by
  constructor
  · intro p l
    rw [raw,if_pos (by omega),west,pair,Word.outside _ _ (by omega),Word.outside _ _ (by omega)]
  intro p l
  rw [exactRow]
  exact Quad.east _ _ _ _ (by rw [←pins,Route.Runner.Product.Balance.length,Word.length];exact l)

end Rule30.Succinct.Charge.Double
