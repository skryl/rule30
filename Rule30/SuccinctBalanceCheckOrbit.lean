import Rule30.SuccinctBalanceCheckChange

/-! The finite installation starts with five independent bits. The ordinary panel changes at each return and repeats after eight visits. Only the word length determines the scheduled visit. -/
namespace Rule30.Succinct.Charge.Check.Switching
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
open Selector (Machine)
set_option maxRecDepth 10000

def program (r : Machine) : Row :=
  let y : Row := fun i =>
    if i= -36 then r.u else if i= -37 then r.v else if i= -38 then r.w else false
  Selector.place y false false false true false ⟨r.g,r.z⟩

def trajectory (r : Machine) : Nat → Machine
  | 0 => r
  | j+1 => (trajectory r j).next

def row (w : List Bool) (r : Machine) := mounted (program r) w

theorem ready (r : Machine) : Ready (program r) ⟨r.g,r.z⟩ := Drive.load _ _ _

theorem initial (r : Machine) : Machine.state (program r) 0=r := by
  simp only [Machine.state,Nat.mul_zero,Drive.Return.start]
  rcases r with ⟨g,z,u,v,w⟩
  decide +revert +kernel

theorem recorded (r : Machine) (j : Nat) : Machine.state (program r) j=trajectory r j := by
  induction j with
  | zero => exact initial _
  | succ j h => rw [(Machine.forever (ready r) j).stored,h,trajectory]

theorem loop (r : Machine) (j : Nat) : trajectory r (j+8)=trajectory r j := by
  rw [←recorded,←recorded,Machine.eight (ready r)]

theorem currentState (r : Machine) (n : Nat) :
    current (program r) n=trajectory r (cycles n) := recorded _ _

theorem before (w : List Bool) (r : Machine) (i : Int) (l : i< -2059) :
    row w r i=false := by
  unfold row mounted
  rw [show i=i+2019-2019 by omega,west _ _ _ _ (by omega),advance,start]
  have g (j : Int) (s : j< -38) : program r j=false := by
    simp only [program,Selector.place,Drive.install,if_pos (show j< -35 by omega),
      if_neg (show j≠ -36 by omega),if_neg (show j≠ -37 by omega),if_neg (show j≠ -38 by omega)]
  rw [g _ (by omega),g _ (by omega),g _ (by omega)]
  rfl

theorem ends (w : List Bool) (r : Machine) :
    (∀i : Int,i< -2059 → row w r i=false) ∧
    (∀i : Int,19+↑(145145*(w.length+1023):Nat)≤i →
      row w r i=Wall.eastern 0 i) ∧ ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨before w r,?_,Wall.rightPeriod 0⟩
  intro i l
  apply Rings.Pilot.Route.Runner.Product.Checker.right
  rw [Rings.Pilot.Route.Runner.Product.Checker.length,align,List.length_append,List.length_replicate]
  have d := bounded w.length
  omega

end Rule30.Succinct.Charge.Check.Switching
