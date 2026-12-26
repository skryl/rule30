import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerCarry

/-! A two-bit update on one untouched finite board.
Three copies precede the eightfold digit weighting. The control
p AND q enters once as a computed wire. The old count is unbounded. -/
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
namespace Dial
open Meter (strip)
variable {x y : Row} {n m : Nat} {p q a d e : Bool}

def triple (w : List Bool) := Rim.copies 3 w
def circuit (w : List Bool) (p q : Bool) := row 2 (triple w) p q true
def port := site 2 2
def contact (w : List Bool) (a : Bool) := arrival 2 (triple w) a

theorem Addition.same (h : Addition x n a d e)
    (g : ∀j≥-↑(n+7:Nat),y j=x j) : Addition y n a d e := by
  obtain ⟨u,v,r,s,t,w⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals unfold strip;rw [Ruler.same g _ _ (by omega)]
  · exact u
  · exact v
  · exact r
  · exact s
  · exact t
  exact w

theorem process (h : Machine x n (budget 2 (3*m)) (feed 2 p q (reference 2 true))) :
    Addition (frame x (flight 2 (3*m) (p&&q))) (site 2 n) (p&&q) (low m) (upper m) := by
  obtain ⟨c,f⟩ := launch (s:=source (prepared (reference 2 true))) h
  rw [c] at f
  obtain ⟨u,v⟩ := convert f
  obtain ⟨g,z⟩ := opened (by omega) u v
  have r := add g z
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc] at r
  exact r

theorem execute (w : List Bool) (p q : Bool) :
    let x := circuit w p q
    let a := decision 2 (triple w) x
    a=(p&&q) ∧
    Addition (frame x (contact w a)) port a (low (w.count true)) (upper (w.count true)) := by
  have h := preparedRow 2 (triple w) p q true
  have t : (triple w).count true=3*w.count true := Rim.tally _ _
  rw [t] at h
  have y := process h
  have r := (command (i:=2) (by decide) (triple w) p q true).1
  dsimp only [circuit]
  rw [r,contact,arrival,t]
  refine ⟨rfl,?_⟩
  rw [←Ruler.add] at y
  apply y.same
  intro j l
  apply Ruler.same (a:=-↑(site 2 2+7:Nat))
  · intro i d
    exact (show row 2 (triple w) p q true i=uncut 2 (triple w) p q true i by
      rw [row,if_neg (by rw [bound,six];omega)])
  exact l

theorem outputs (w : List Bool) (p q : Bool) :
    let x := circuit w p q
    let t := contact w (p&&q)
    let m := w.count true
    run x (t+5) (↑t-↑port-2)=upper (m+(p&&q).toNat) ∧
    run x (t+6) (↑t-↑port)=low (m+(p&&q).toNat) ∧
    run x (t+6) (↑t-↑port-1)=(!upper m) := by
  obtain ⟨u,v⟩ := execute w p q
  rw [u] at v
  have z := v.read _
  unfold strip at z
  rw [←Ruler.add,←Ruler.add,Ruler.frame,Ruler.frame,Ruler.frame] at z
  dsimp only
  rw [show -↑(port+7:Nat)+↑(contact w (p&&q)+5:Nat)=(↑(contact w (p&&q))-↑port-2:Int) by omega,
      show -↑(port+6:Nat)+↑(contact w (p&&q)+6:Nat)=(↑(contact w (p&&q))-↑port:Int) by omega,
      show -↑(port+7:Nat)+↑(contact w (p&&q)+6:Nat)=(↑(contact w (p&&q))-↑port-1:Int) by omega] at z
  exact z
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
