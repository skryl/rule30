import Rule30.SuccinctBalanceCheckBand
import Rule30.LampStopCarrier29RimQuarterRepeat

/-! A ten-site interval in the moving frame supplies a high at every tick on the same period-35 background. -/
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

namespace Router
open Rings.Pilot.Route.Runner.Product (Pairs)

def edge (n : Nat) : Int := 34+735*(↑n+6)

def witness (i : Fin 29) : Fin 10 :=
  ([0,3,1,0,0,9,7,5,3,1,0,1,0,2,0,2,0,1,0,1,0,1,0,1,0,1,0,1,0][i.val]?).getD 0

theorem high (t : Nat) :
    ∃i : Fin 10, LampStop.Carrier29.east t i.val=true := by
  have h : ∀d : Fin 29, LampStop.Carrier29.east d.val (witness d).val=true := by
    decide +kernel
  exact ⟨witness ⟨t%29,by omega⟩,by simpa [LampStop.Carrier29.east] using h ⟨t%29,by omega⟩⟩

theorem background (r : Machine) (w : List Bool) (v : Pairs) (t i : Nat) :
    right (row r w v) t (edge w.length+↑i)=LampStop.Carrier29.east t i := by
  induction t generalizing i with
  | zero =>
    rw [start,(extent _ _ _).2.1 _ (by unfold edge;omega),Wall.eastern,
      show ((edge w.length+↑i-↑(715*0:Nat)+1)%35).toNat=i%35 by unfold edge;omega]
    simp [LampStop.Carrier29.east]
  | succ t ih =>
    rw [advance,LampStop.Carrier29.Rim.Adjust.Quarter.Register.eastStep,
       show edge w.length+↑i+1=edge w.length+↑(i+1:Nat) by omega,
       show edge w.length+↑i+2=edge w.length+↑(i+2:Nat) by omega,ih,ih,ih]

theorem supply (r : Machine) (w : List Bool) (v : Pairs) :
    Band (row r w v) (edge w.length) 9 := by
  intro t
  obtain ⟨i,h⟩ := high t
  exact ⟨edge w.length+↑i.val,by omega,by omega,(background r w v t i.val).trans h⟩

end Router

end Rule30.Succinct.Charge.Check.Switching
