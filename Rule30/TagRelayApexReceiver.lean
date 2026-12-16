import Rule30.TagRelayApexLane
import Rule30.TagRelaySixteenArm

/-! One installation formula for any receiver certified against
the sixteen Apex delays. Site and time refer to the original row,
including the 662-tick launch. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)

def route (r : Receiver) (n : Nat) (y : Row) := load (r.arm plan west n y)

variable {r : Receiver} {x y : Row} {i : Nibble} {n w v : Nat}

theorem routed (g : Ready x (route r n y) i) (l : 148≤n) :
    Corridor (start x) n i := by
  apply loaded g l
  intro j h _
  rw [Receiver.arm,if_neg (by omega)]

theorem received (g : Ready x (route r n y) i) (l : 148≤n)
    (a : r.Align) (c : r.Calm 243) (h : r.Works (delay i) w v) :
    LeftEq (view (run x (2162+10*n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) y ∧
    Has (view (run x (2162+10*n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) 0 w v := by
  have u := (launch (y:=r.arm plan west n y) g).1
  have e := Receiver.receive (routed g l).sent u
    (by change -1736-9*(n:Int)≤0;omega) a c
    (by change 9*delay i≤243;have := range i;omega) h
  have f : view (run (start x) (r.flight plan n)) (r.place plan n)=
      view (run x (2162+10*n+r.ticks)) (↑n-881-↑r.width+↑r.ticks) := by
    have b : r.flight plan n=1500+10*n+r.ticks := rfl
    have z : plan.rail n= -1736-9*↑n := rfl
    funext j
    rw [start,Fir.view_run,←run_add,view,view,view,Receiver.place,b,z]
    congr 1 <;> omega
  rwa [f] at e

end Rule30.TagRelay.Apex
