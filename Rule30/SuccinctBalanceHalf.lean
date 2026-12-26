import Rule30.SuccinctBalanceCommon

/-! The half adder is present at a fixed time even when the
selected operands differ. Its neighboring zero lets a single
physical update combine the two digits into OR. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 8000000

def half (x : Row) (o : Int) (a b : Bool) :=
  x o=false ∧ x (o+1)=(a ^^ b) ∧ x (o+2)=(a && b) ∧ x (o+3)=(!(a || b))

theorem digits (a b : Bool) :
    let z := phase (a.toNat+b.toNat) 46
    z.testBit 18=false ∧ z.testBit 17=(a ^^ b) ∧
      z.testBit 16=(a && b) ∧ z.testBit 15=(!(a || b)) := by
  cases a <;> cases b <;> decide +kernel

variable {x : Row} {o : Int} {v : Plan} {w : List Bool} {t : Nat} {a b : Bool}

theorem nextOR (f : half (run x t) o a b) :
    run x (t+1) (o+1)=(a || b) := by
  rw [Rule30.run,Rule30.step,localRule,show o+1-1=o by omega,show o+1+1=o+2 by omega,
    f.1,f.2.1,f.2.2.1]
  cases a <;> cases b <;> decide

theorem halfAdder (h : Tile.first (row v w b) t) (j : Nat) :
    let a := v (count w+j)
    half (run (row v w b) (t+21618*j+10783)) (-4308-7714*↑j) a.1 a.2 := by
  have r (i : Nat) (f : i≤18) := common h j 46 i (by decide) (by omega)
  obtain ⟨c,d,e,f⟩ := digits (v (count w+j)).1 (v (count w+j)).2
  refine ⟨?_,?_,?_,?_⟩
  · rw [show -4308-7714*(↑j:Int)= -4355-7714*↑j+19+↑(46:Nat)-↑(18:Nat) by omega]
    exact (r 18 (by decide)).trans c
  · rw [show -4308-7714*(↑j:Int)+1= -4355-7714*↑j+19+↑(46:Nat)-↑(17:Nat) by omega]
    exact (r 17 (by decide)).trans d
  · rw [show -4308-7714*(↑j:Int)+2= -4355-7714*↑j+19+↑(46:Nat)-↑(16:Nat) by omega]
    exact (r 16 (by decide)).trans e
  rw [show -4308-7714*(↑j:Int)+3= -4355-7714*↑j+19+↑(46:Nat)-↑(15:Nat) by omega]
  exact (r 15 (by decide)).trans f

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim

namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
attribute [local irreducible] Rule30.run

theorem add (v u : Word) (a : List Bool) (j : Nat) :
    let x := machine.explicit.row (encode v u a true)
    let t := 11808+29332*(26*(2^a.length-1)+value a)+21618*j
    let o : Int := -4308-7714*↑j
    let p := v.bit (value a+j)
    let q := u.bit (value a+j)
    Quad.half (run x t) o p q ∧ run x (t+1) (o+1)=(p || q) := by
  rw [installed]
  let t := 1025+29332*(26*(2^a.length-1)+value a)
  have h := (firstAt v u a true t).mpr ⟨rfl,rfl⟩
  rw [board,exactRow] at h ⊢
  have g := Quad.halfAdder h j
  simp only [pair,addressAt] at g
  rw [show t+21618*j+10783=11808+29332*(26*(2^a.length-1)+value a)+21618*j by
    unfold t;omega] at g
  exact ⟨g,Quad.nextOR g⟩

end Rule30.Succinct.Charge.Double
