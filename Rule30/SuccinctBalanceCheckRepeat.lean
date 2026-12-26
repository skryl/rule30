import Rule30.SuccinctBalanceCheckVisits

/-! An unbounded family of lengths for which both the selected product gate and the fifth register give the nonzero test at the same absolute site one tick apart. -/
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

def seedState : Machine := ⟨true,true,true,true,false⟩
def point : Machine := ⟨true,false,true,false,false⟩

theorem cycle (r : Machine) (m k : Nat) : trajectory r (m+8*k)=trajectory r m := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [Nat.mul_succ,←Nat.add_assoc,loop,h]

theorem pointState (n : Nat) (l : (n+1001)/1024%8=0) :
    trajectory seedState (cycles n)=point := by
  rw [show cycles n=2+8*(33+12383*((n+1001)/1024/8)) by unfold cycles;omega,
    cycle]
  rfl

theorem output : after point false=true := by decide +kernel

theorem both (w : List Bool) (l : (w.length+1001)/1024%8=0) :
    let x := row w seedState
    let t := time w.length+26
    (∀j,j≤cycles w.length → Visit x j (trajectory seedState j)) ∧
    run x t (-2056+↑t)=(!trigger w) ∧
    run x t (-2055+↑t)=(!trigger w) ∧
    run x (t+1) (-2057+↑(t+1:Nat))=(!trigger w) := by
  have h := execute seedState w
  dsimp only at h
  rw [pointState _ l,output] at h
  unfold right at h
  refine ⟨h.1,h.2.1.trans ?_,h.2.2.1.trans ?_,h.2.2.2.2.2.trans ?_⟩ <;>
    cases trigger w <;> rfl

theorem sample (w : List Bool) (l : w.length≤22) :
    run (row w seedState) 2180869 2178813=(!trigger w) ∧
    run (row w seedState) 2180870 2178813=(!trigger w) := by
  obtain ⟨_,a,_,b⟩ := both w (by omega)
  have d : time w.length=2180843 := by unfold time cycles;omega
  rw [d] at a b
  exact ⟨a,b⟩

end Rule30.Succinct.Charge.Check.Switching
