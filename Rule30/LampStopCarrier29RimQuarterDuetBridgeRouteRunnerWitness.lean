import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAlarm
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerRead

/-! Two equal-size programs with the same number of ones
and the same final header. One deposits one charge, the other two.
The next block distinguishes the two positive counts, overwrites
its own marker and drives the stationary alarm on exactly one row. -/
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
set_option maxRecDepth 1800
set_option maxHeartbeats 850000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Feedback
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)

def steps : List Bool → List Op
  | [] => []
  | b::u => .write b :: .charge :: steps u

theorem tail (b : Bool) (u : List Bool) (a : Bool) (j : Nat) :
    bit (stream (b::u)) a (j+1)=bit (stream u) (Logic.output a b) j ∧
    total (stream (b::u)) a (j+1)=(Logic.output a b).toNat+
      total (stream u) (Logic.output a b) j := by
  induction j with
  | zero => simp [bit,total,stream]
  | succ j ih =>
    have h : bit (stream (b::u)) a (j+1+1)=bit (stream u) (Logic.output a b) (j+1) := by
      rw [bit,ih.1,bit]
      rfl
    refine ⟨h,?_⟩
    rw [total,h,ih.2,total,Nat.add_assoc]

theorem score (u : List Bool) (a : Bool) :
    eval (steps u) a=bit (stream u) a u.length ∧
    cost (steps u) a=total (stream u) a u.length := by
  induction u generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b u ih =>
    have z := tail b u a u.length
    have y := ih (Logic.output a b)
    rw [List.length_cons,z.1,z.2]
    change eval (steps u) (Logic.output a b)=_ ∧
      0+((Logic.output a b).toNat+cost (steps u) (Logic.output a b))=_
    rw [Nat.zero_add,y.1,y.2]
    exact ⟨rfl,rfl⟩

def program (u : List Bool) : Program := [⟨.any,steps u⟩,⟨.twice,[.write true,.charge]⟩]

theorem decision (u : List Bool) :
    count [] (program u)=(!decide (1<total (stream u) false u.length)).toNat := by
  change cost [.write true,.charge] (Test.twice.take (cost (steps u) false))=_
  rw [(score u false).2]
  have p (a : Bool) : cost [.write true,.charge] a=(!a).toNat := by cases a <;> rfl
  rw [p]
  rfl

theorem twice (u : List Bool) (t : Nat) :
    detector.fires (run (board [] (program u)) t) ↔
      t=Dock.date (contact [] (program u)) ∧ 2≤total (stream u) false u.length := by
  rw [alarm,decision]
  by_cases f : 1<total (stream u) false u.length
  · simp [f];omega
  simp [f];omega

def A := [true,true,false,false]
def B := [true,false,true,false]

theorem matched :
    A.length=B.length ∧ A.count true=B.count true ∧
    eval (steps A) false=eval (steps B) false ∧
    cost (steps A) false=1 ∧ cost (steps B) false=2 ∧
    contact [] (program A)=26999 ∧ contact [] (program B)=26999 ∧
    shift [] (program A)= -309400 ∧ shift [] (program B)= -309400 :=
  by decide +kernel

theorem trace (u : List Bool) (l : u=A ∨ u=B) :
    let b := decide (1<cost (steps u) false)
    let x := board [] (program u)
    run x 18860 301999=b ∧ run x 19581 301758=b := by
  have h := high [] [⟨.any,steps u⟩] [] .twice [.write true,.charge]
  have y := live [] [⟨.any,steps u⟩] [] .twice [.write true] [.charge]
  let p : Program := [⟨.any,steps u⟩]
  let all := program u
  let b := decide (1<cost (steps u) false)
  let t := Fan.base (slots [] all)+(duration p+(Rearm.ticks Test.twice.lead+moment Test.twice.mode 0))
  let j := Carrier29.port (slots [] all)+size p+Rearm.span Test.twice.lead+9727
  let t' := Fan.base (slots [] all)+(duration p+(Test.twice.duration+ticks [.write true]+29*cost [.write true] b))
  let j' := Carrier29.port (slots [] all)+size p+Test.twice.width+rays [.write true]
  have dims : t=18860 ∧ -↑j+↑t-shift [] all=301999 ∧
      t'=19581 ∧ 1-↑j'+↑t'-shift [] all=301758 := by
    rcases l with rfl|rfl <;> decide +kernel
  change run (board [] all) t (-↑j+↑t-shift [] all)=b at h
  change run (board [] all) t' (1-↑j'+↑t'-shift [] all)=(!eval [.write true] b) at y
  have e (d : Bool) : (!eval [.write true] d)=d := by cases d <;> rfl
  rw [dims.2.1,dims.1] at h
  rw [dims.2.2.2,dims.2.2.1,e] at y
  exact ⟨h,y⟩

theorem distinguish (t : Nat) :
    ¬detector.fires (run (board [] (program A)) t) ∧
    (detector.fires (run (board [] (program B)) t) ↔ t=2057977) := by
  rw [twice,twice]
  have h : ¬2≤total (stream A) false A.length := by decide
  have y : 2≤total (stream B) false B.length := by decide
  rw [show contact [] (program B)=26999 by decide +kernel,
    show Dock.date 26999=2057977 by decide]
  simp [h,y]

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
