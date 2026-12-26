import Rule30.SuccinctBalanceCheckInputs

/-! A computed zero chooses between XOR and a two-control flip of a third register. The proof follows five neighboring physical cells into three and then one. The leading complement is wired at initialization. -/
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

def intermediate (a b e z : Bool) : Nat → Bool
  | 0 => b ^^ e
  | 1 => !(b ^^ (a && z))
  | _ => a && !z

theorem reduce (a b e z : Bool) :
    ∀i : Fin 3,(lane a b e z i.val ^^ (lane a b e z (i.val+1) || lane a b e z (i.val+2)))=
      intermediate a b e z i.val := by decide +revert

theorem result (a b e z : Bool) :
    (intermediate a b e z 0 ^^ (intermediate a b e z 1 || intermediate a b e z 2))=
      !(e ^^ (a && (z || b))) := by decide +revert

theorem useCells (h : Selector.Holds y false true a b e) (w : List Bool)
    (i : Nat) (l : i<3) :
    right (coupled (pad w) y true) (tick w.length+1) (-2052+↑i)=
      intermediate a b e (trigger w) i := by
  rw [advance,show (-2052:Int)+↑i+1= -2052+↑(i+1:Nat) by omega,
    show (-2052:Int)+↑i+2= -2052+↑(i+2:Nat) by omega,
    gather h w i (by omega),gather h w (i+1) (by omega),gather h w (i+2) (by omega)]
  exact reduce a b e _ ⟨i,l⟩

theorem finish (h : Selector.Holds y false true a b e) (w : List Bool) :
    right (coupled (pad w) y true) (tick w.length+2) (-2052)=
      !(e ^^ (a && (trigger w || b))) := by
  rw [advance]
  have r := useCells h w 0 (by decide)
  have s := useCells h w 1 (by decide)
  have t := useCells h w 2 (by decide)
  change right _ _ (-2052)=_ at r
  change right _ _ (-2052+1)=_ at s
  change right _ _ (-2052+2)=_ at t
  rw [r,s,t]
  exact result a b e _

theorem execute (w : List Bool) (a b e : Bool) :
    let x := board w false true a b (!e)
    let t := tick w.length
    (∀j,j<loops w.length → reply x j=(!(e ^^ b))) ∧
    right x t (-2049)=trigger w ∧
    right x t (-2048)=(a ^^ !trigger w) ∧
    right x (t+1) (-2050)=(a && !trigger w) ∧
    run x (t+2) (-2052+↑(t+2:Nat))=
      (e ^^ (if trigger w then a else (a && b))) := by
  have h := Selector.loaded false true a b (!e)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j l
    refine (reads h w j l).trans ?_
    cases b <;> cases e <;> rfl
  · exact gather h w 3 (by decide)
  · exact gather h w 4 (by decide)
  · exact useCells h w 2 (by decide)
  have k := finish h w
  unfold right at k
  refine k.trans ?_
  cases trigger w <;> cases a <;> cases b <;> cases e <;> rfl

end Rule30.Succinct.Charge.Check
