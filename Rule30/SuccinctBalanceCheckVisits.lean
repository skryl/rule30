import Rule30.SuccinctBalanceCheckOrbit

/-! Read the address, product, both operand writes and two accumulator operations on every visit before the conditional write, all on one physical row. -/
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

def tap (x : Row) (j f i : Nat) := right x (8192*j+f) (-2019-↑i)

structure Visit (x : Row) (j : Nat) (r : Machine) : Prop where
  address : tap x j 0 35=r.address
  product : tap x j 193 37=r.source
  access : tap x j 277 38=(r.w ^^ Selector.select (r.g && r.z) r.u r.v)
  high : tap x j 651 36=(r.u ^^ tap x j 0 35)
  low : tap x j 651 37=(r.v ^^ !tap x j 0 35)
  read : tap x j 987 38=(r.w ^^ Selector.select (tap x j 0 35) r.u r.v)

variable {w : List Bool} {j : Nat}

theorem relay (r : Machine) (h : j≤cycles w.length)
    (f i : Nat) (l : f≤1771) (s : 2≤i) :
    tap (row w r) j f i=Drive.cell (program r) (8192*j+(f+1)) (-↑i) := by
  have d := quiet w
  unfold time at d
  rw [tap,row,show (-2019:Int)-↑i= -↑i-2019 by omega,compare (ready r) (by omega) _ (by omega),
    show 1+(8192*j+f)=8192*j+(f+1) by omega]

theorem visits (r : Machine) (h : j≤cycles w.length) :
    Visit (row w r) j (trajectory r j) := by
  have a := Machine.forever (ready r) j
  rw [recorded] at a
  have z : tap (row w r) j 0 35=Machine.key (program r) j :=
    relay r h 0 35 (by decide) (by decide)
  refine ⟨z.trans a.form,?_,?_,?_,?_,?_⟩
  · exact (relay r h 193 37 (by decide) (by decide)).trans a.toffoli
  · exact (relay r h 277 38 (by decide) (by decide)).trans a.nonlinear
  · rw [z];exact (relay r h 651 36 (by decide) (by decide)).trans a.writeU
  · rw [z];exact (relay r h 651 37 (by decide) (by decide)).trans a.writeV
  rw [z];exact (relay r h 987 38 (by decide) (by decide)).trans a.read

theorem execute (r : Machine) (w : List Bool) :
    let x := row w r
    let m := cycles w.length
    let s := trajectory r m
    let z := trigger w
    let t := time w.length+26
    (∀j,j≤m → Visit x j (trajectory r j)) ∧
    right x t (-2056)=(s.v ^^ (s.g && if z then s.z else s.u)) ∧
    right x t (-2055)=nextU s z ∧ right x t (-2054)=nextZ s z ∧
    right x t (-2057)=backing s ∧
    run x (t+1) (-2057+↑(t+1:Nat))=(after s false ^^ (z && !s.z && !s.v)) := by
  have f := act (ready r) w
  have g := nextWrite (ready r) w
  simp only [currentState] at f g
  exact ⟨fun _ l => visits r l,f.1,f.2.1,f.2.2.1,f.2.2.2.1,g⟩

end Rule30.Succinct.Charge.Check.Switching
