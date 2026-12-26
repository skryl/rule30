import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceBoard

/-! An event-triggered charge and its physical consumption.
The second program sees zero or one according to the first wire.
At the next pair boundary both trajectories again have unit lag. -/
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
set_option maxRecDepth 2900
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (Machine West)
variable {x : Row} {v : Bits} {n i k j t : Nat} {b : Bool} {w : List Bool}

def answer (x : Row) (t : Nat) := run x (t+3310) (-1556)

theorem consume (h : Machine x n 0 (feed v i)) :
    nand x n 0=(!(v i)) ∧ both x n 0=v i ∧
    Machine (frame x 5390) (n+7333) (both x n 0).toNat (after v i) ∧
    flag (frame x 5390) (n+7333) 0=(!both x n 0) ∧
    both (frame x 5390) (n+7333) 0=(!both x n 0) ∧
    Machine (frame x 10780) (n+14666) 1 (feed v (i+1)) := by
  have a := pairStep h
  rw [split] at h
  have y := wires (p:=v i) (q:=true) (s:=after v i) h (Nat.le_refl 0)
  rw [decide_eq_true (Eq.refl (0:Nat)),Bool.and_true] at y
  obtain ⟨f,z1,z2⟩ := y
  rw [f,Bool.true_and] at z1 z2
  have u := returnBoth (p:=v i) (q:=true) (s:=after v i) h
  rw [Nat.zero_add] at u
  have z := wires (p:=!(v i)) (q:=true) (s:=feed v (i+1)) u (Nat.zero_le _)
  have e : decide (0=(both x n 0).toNat)=(!both x n 0) := by cases both x n 0 <;> decide
  rw [e] at z
  refine ⟨z1,z2,u,z.1,?_,a⟩
  rw [z.2.2,z.1,z2,Bool.and_true,Bool.and_self]

/-- No appointment among the hypotheses. All four readouts and
the two machine states are on the orbit which fired the detector. -/
theorem select (h : Tile.first (row v w b) t) :
    let z := row v w b
    run z (t+2737) (-1366)=(!(v (count w))) ∧
    answer z t=v (count w) ∧
    Machine (frame z (t+4371)) (ray w+7333) (answer z t).toNat (after v (count w)) ∧
    run z (t+5390) (-2412)=(!answer z t) ∧
    run z (t+8700) (-3499)=(!answer z t) ∧
    Machine (frame z (t+9761)) (ray w+14666) 1 (feed v (count w+1)) := by
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  have y := consume (reached v w)
  unfold flag nand both at y
  simp only [Nat.mul_zero,Nat.add_zero,←Ruler.add] at y
  dsimp only [answer]
  rw [show 6+14666*count w+3756=whenZero w+2737 by unfold whenZero;omega,
    show 6+14666*count w+4329=whenZero w+3310 by unfold whenZero;omega,
    show 6+14666*count w+5390+1019=whenZero w+5390 by unfold whenZero;omega,
    show 6+14666*count w+5390+4329=whenZero w+8700 by unfold whenZero;omega,
    show 6+14666*count w+5390=whenZero w+4371 by unfold whenZero;omega,
    show 6+14666*count w+10780=whenZero w+9761 by unfold whenZero;omega] at y
  rw [Ruler.frame,Ruler.frame,Ruler.frame,
    Ruler.frame,
    show (1:Int)-↑(ray w+5127:Nat)+↑(whenZero w+2737:Nat)= -1366 by unfold whenZero ray;omega,
    show (1:Int)-↑(ray w+5890:Nat)+↑(whenZero w+3310:Nat)= -1556 by unfold whenZero ray;omega,
    show (-↑(ray w+7333+1492:Nat):Int)+↑(whenZero w+5390:Nat)= -2412 by unfold whenZero ray;omega,
    show (1:Int)-↑(ray w+7333+5890:Nat)+↑(whenZero w+8700:Nat)= -3499 by unfold whenZero ray;omega] at y
  exact y

theorem forward (h : Machine x n k (feed v i)) (j : Nat) :
    Machine (frame x (10780*j)) (n+14666*j) (k+j) (feed v (i+j)) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    have y := pairStep ih
    rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc k,Nat.add_assoc i] at y
    rw [Nat.mul_succ,Nat.mul_succ]
    exact y

theorem continueAfter (h : Tile.first (row v w b) t) (j : Nat) :
    Machine (frame (row v w b) (t+9761+10780*j)) (ray w+14666+14666*j)
      (1+j) (feed v (count w+1+j)) := by
  rw [Ruler.add]
  exact forward (select h).2.2.2.2.2 j

def parity : Bits := fun i => decide (i%2=1)

theorem popcount (h : Tile.first (row parity w b) t) :
    answer (row parity w b) t=decide (w.count true%2=1) := by
  rw [(select h).2.1,parity,decide_eq_decide]
  unfold count
  omega

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
