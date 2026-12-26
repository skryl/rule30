import Rule30.SuccinctBalanceThirdStock
import Rule30.SuccinctBalanceThirdDigits

/-! Full adders repeat on one orbit. The unmodified count
reaches the fourth operation. Its three compensating charges then
restore a common phase for the next independent instance. -/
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
namespace Product.Balance.Triple
open Rearm (Machine West)

attribute [local irreducible] Rule30.run
set_option maxHeartbeats 4800000
set_option maxRecDepth 4200
variable {v : Plan} {s : RingScan.Tape} {n k i j : Nat} {x : Row}

theorem charged (h : Machine x n k (feed v i)) :
    Machine (frame x 16170) (n+21999) (k+sum (v i))
      (spare (tail (v i) (feed v (i+1)))) := by
  rw [unfoldFeed] at h
  have f := cellStep (cellStep (cellStep h))
  rw [←Ruler.add,←Ruler.add,Nat.add_assoc n,Nat.add_assoc n,Nat.add_assoc k,Nat.add_assoc k] at f
  exact f

theorem arrived (h : Machine x n k (feed v i)) :
    Machine (frame x 16658) (n+22714) (k+sum (v i))
      (tail (v i) (feed v (i+1))) := by
  have z := (advancePad (charged h)).1
  rw [←Ruler.add,Nat.add_assoc n] at z
  exact z

theorem added (h : Machine x n 0 (feed v i)) :
    wordAt (frame x 17705) (-↑(n+24157:Nat)) (sum (v i)) := by
  have f := charged h
  rw [Nat.zero_add] at f
  have g := read (s:=Feedback.load (direct (!(v i).1) true) (Feedback.close
    (cell (!(v i).2.1) (cell (!(v i).2.2) (feed v (i+1)))))) f (small (v i))
  rw [←Ruler.add,Nat.add_assoc n] at g
  exact g

theorem restored (h : Machine x n k (feed v i)) :
    Machine (frame x 32828) (n+44713) (k+3) (feed v (i+1)) := by
  have f := cellStep (cellStep (cellStep (arrived h)))
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Nat.add_assoc n,Nat.add_assoc n,Nat.add_assoc n,
    show k+sum (v i)+(!(v i).1).toNat+(!(v i).2.1).toNat+(!(v i).2.2).toNat=k+3 by
      unfold sum
      cases (v i).1 <;> cases (v i).2.1 <;> cases (v i).2.2 <;> simp <;> omega] at f
  exact f

theorem advance (h : Machine x n k (feed v i)) :
    Machine (frame x 32915) (n+44713) k (feed v (i+1)) := by
  have f := restored h
  have g := f.live
  rw [show 29*(k+3)=29*3+29*k by omega] at g
  have y := Rearm.common (s:=feed v (i+1)) f.space g (by
    rw [fixedPeriods (fixed _ _)];exact f.west)
  rw [←Ruler.add] at y
  exact y

theorem ongoing (h : Machine x n k (feed v i)) (j : Nat) :
    Machine (frame x (32915*j)) (n+44713*j) k (feed v (i+j)) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    have f := advance ih
    rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc i] at f
    rw [Nat.mul_succ,Nat.mul_succ]
    exact f

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
