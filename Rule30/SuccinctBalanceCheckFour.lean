import Rule30.SuccinctBalanceCheckBoard
import Rule30.SuccinctBalanceCheckCards

/-! A computed dot product selects through four independently specified tables. The fourth physical output starts a continued chain with uncontrolled later tables. -/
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
namespace Router.Series
open Rings.Pilot.Route hiding right
open Runner.Product (Pairs dot)
open Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open LampStop.Carrier29 hiding start

def seed (u : Fin 256) (w : List Bool) (v : Pairs) := board (data u.val) w v
def inputBit (w : List Bool) (v : Pairs) := decide (w.count true+dot v≠0)

theorem operations (u : Fin 256) (w : List Bool) (v : Pairs) :
    let x := seed u w v
    let t := firstTick w.length v.length
    let n := ray v.length
    right x t (-↑n-40)=inputBit w v ∧
      performs x t (-↑n-40) (instructions u.val) := by
  have h := startFour (checked u) (actual (data u.val) w v)
  rw [show stamp w.length v.length+453+28=firstTick w.length v.length
     by unfold firstTick;omega] at h
  exact h

theorem four (u : Fin 256) (w : List Bool) (v : Pairs) :
    let x := seed u w v
    let t := firstTick w.length v.length
    let f := t+duration (instructions u.val)
    let n := ray v.length
    run x t (-↑n-40+↑t)=inputBit w v ∧
    run x f (-↑n-52+↑f)=result (inputBit w v) (instructions u.val) := by
  obtain ⟨e,g⟩ := operations u w v
  have h := g.output
  rw [e,show (instructions u.val).length=4 by rfl,
    show (-↑(ray v.length):Int)-40-3*↑(4:Nat)= -↑(ray v.length)-52 by omega] at h
  unfold right at h e
  exact ⟨e,h⟩

theorem band (u : Fin 256) (w : List Bool) (v : Pairs) :
    Band (seed u w v) (edge w.length) 9 := by
  let r : Machine := ⟨false,false,false,false,false⟩
  intro t
  obtain ⟨i,a,b,c⟩ := supply r w v t
  refine ⟨i,a,b,?_⟩
  unfold right at *
  exact Eq.trans (Ruler.same (x:=seed u w v) (y:=row r w v) (a:=edge w.length)
    (fun j l => ((ends (data u.val) w v).2.1 j (by unfold edge at l;omega)).trans
      ((extent r w v).2.1 j (by unfold edge at l;omega)).symm) t i a) c

theorem further (u : Fin 256) (w : List Bool) (v : Pairs) :
    let x := seed u w v
    let i := (-↑(ray v.length):Int)-52
    let t := firstTick w.length v.length+duration (instructions u.val)
    let j := edge w.length+9
    let answer := Relay.output x j i t
    answer 0=result (inputBit w v) (instructions u.val) ∧
    ∀n, t+2*n≤Relay.date x j i t n ∧
      run x (Relay.date x j i t n) (i-3*↑n+↑(Relay.date x j i t n))=answer n ∧
      answer (n+1)=Relay.applyBit (Relay.entry x j i t n) (answer n) := by
  refine ⟨?_,?_⟩
  · simp only [Relay.output,Relay.state,Relay.port,Relay.date,
      show ∀i, Relay.site i 0=i by intro i;unfold Relay.site;omega,right]
    exact (four u w v).2
  intro n
  refine ⟨Relay.unbounded _ _ _ _ _,?_,?_⟩
  · unfold Relay.output Relay.state Relay.port Relay.site right
    rfl
  exact (band u w v).handoff (i:= -↑(ray v.length)-52) (by unfold edge;omega)
    (firstTick w.length v.length+duration (instructions u.val)) n

end Router.Series

end Rule30.Succinct.Charge.Check.Switching
