import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerBoard

/-! Two literal cells at installation, selected digits of
an unknown population, and two subsequent physical writes on
one ordinary orbit. Both free pins are raw initial cells. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
variable {x : Row} {n k m : Nat} {p q b : Bool} {s : RingScan.Tape}
def board (w : List Bool) (p q b : Bool) := seed w (pins p q (fun _ => false)) b

theorem installed (w : List Bool) (p q b : Bool) :
    board w p q b (-2021)=p ∧ board w p q b (-2022)=q ∧
    ∀i≤(-2023:Int),board w p q b i=false := by
  refine ⟨?_,?_,?_⟩
  · rw [board,seed,if_pos (by decide),pins,Rec.concat,if_pos (by decide)]
    cases p <;> cases q <;> decide
  · rw [board,seed,if_pos (by decide),pins,Rec.concat,if_pos (by decide)]
    cases p <;> cases q <;> decide
  intro i l
  rw [board,seed,if_pos (by omega),pins,Rec.concat,if_neg (by omega)]

theorem loaded (h : Shows x n (wave 54)) (g : West x n=pins p q s) :
    ∃s,West (frame x 54) n=pins p (q ^^ p) s := by
  have z : Strip x n 2 (code p q) := by
    intro i l
    rw [g,pins,Rec.concat,if_pos l]
  have a := (z.apply h).residue (z:=code p (q ^^ p)) (by
    cases p <;> cases q <;> decide +kernel)
  rw [show (wave 54).length=54 by simp [wave]] at a
  refine ⟨drop (West (frame x 54) n) 2,?_⟩
  funext i
  rw [pins,Rec.concat]
  split
  · exact a _ (by assumption)
  rw [drop,show 2+(i-2)=i by omega]

theorem computed (w : List Bool) (p q : Bool) :
    let x := board w p q true
    let t := total w
    let a := low (w.count true)
    let b := upper (w.count true)
    run x t (↑t-2020)=a ∧
    run x (t+1) (↑t-2020)=(!(p ^^ a)) ∧
    run x (t+2) (↑t-2020)=(if p then q ^^ b else !(q ^^ a)) := by
  dsimp only
  obtain ⟨u,v⟩ := live w (pins p q (fun _ => false))
  obtain ⟨z,r⟩ := loaded u (west _ _ _)
  have e := v.first.2.1
  have f := (v.push r).1
  have g := v.read r
  rw [←Ruler.add,←phase,(awake w).1] at e
  rw [fst,←Ruler.add,←Nat.add_assoc,←phase,(awake w).1] at f
  rw [snd,←Ruler.add,←Nat.add_assoc,←phase,(awake w).1,(awake w).2] at g
  rw [Ruler.frame,show 1-↑(2021:Nat)+↑(total w)= (↑(total w)-2020:Int) by omega] at e
  rw [Ruler.frame,show -↑(2021:Nat)+↑(total w+1:Nat)= (↑(total w)-2020:Int) by omega] at f
  rw [Ruler.frame,show -↑(2021+1:Nat)+↑(total w+2:Nat)= (↑(total w)-2020:Int) by omega] at g
  refine ⟨e,f,g.trans ?_⟩
  cases p <;> cases q <;> cases low (w.count true) <;> cases upper (w.count true) <;> rfl
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
