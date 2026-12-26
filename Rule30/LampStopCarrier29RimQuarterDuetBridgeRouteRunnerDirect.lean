import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerTrigger

/-! A finite input controls first depletion on a
fixed pair of backgrounds. Both stationary gates and all subsequent
machines are proved on the unedited orbit. -/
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
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)
variable {x : Row} {n j k : Nat} {p q : Bool}

def pins (w : List Bool) :=
  List.replicate (22*w.length) true ++ copies 4422 w ++ List.replicate (22*w.length) false
def weight (w : List Bool) := 17*w.length+w.count true
def stepsToZero (p q : Bool) (w : List Bool) := (66+(p&&q).toNat)*weight w
def stock (p q : Bool) := supply (direct p q) 67
def board (p q : Bool) (w : List Bool) := Wall.startFrom 0 (stock p q) (pins w)
def stamp (j : Nat) := 1025+7333*j

theorem pinLength (w : List Bool) : (pins w).length=0+203*(22*w.length) := by
  simp only [pins,List.length_append,Rim.width,List.length_replicate]
  omega

theorem pinWeight (p q : Bool) (w : List Bool) :
    3416*(22*w.length)+(pins w).count true=rate p q*stepsToZero p q w := by
  cases p <;> cases q <;>
    simp [pins,List.count_append,List.count_replicate,Rim.tally,rate,stepsToZero,weight] <;> omega

theorem init (p q : Bool) (w : List Bool) :
    Machine (frame (board p q w) 6) 2 (rate p q*stepsToZero p q w) (stock p q) := by
  have y := Wall.launchFrom (stock p q) (pins w) (pinLength w)
  rw [pinWeight p q] at y
  exact y

theorem returns (h : Machine x n (rate p q*k) (stock p q)) (l : j≤k) :
    Machine (frame x (7333*j)) (n+7333*j) (rate p q*(k-j)) (stock p q) := by
  obtain ⟨_,a,b,c⟩ := schedule p q
  have y := decrease (rate p q) c h j (Nat.mul_le_mul_left _ l)
  rw [a,b,←Nat.mul_sub] at y
  exact y

theorem epoch (p q : Bool) (w : List Bool) (l : j≤stepsToZero p q w) :
    Machine (frame (board p q w) (6+7333*j)) (2+7333*j)
      (rate p q*(stepsToZero p q w-j)) (stock p q) := by
  rw [Ruler.add]
  exact returns (init p q w) l

theorem spentHere (p q : Bool) (w : List Bool) (l : j≤stepsToZero p q w) :
    let z := board p q w
    let t := stamp j
    run z t (-469)=decide (j=stepsToZero p q w) ∧
    run z (t+2737) (-1366)=(run z t (-469) && !(p&&q)) ∧
    run z (t+3310) (-1556)=(run z t (-469) && (p&&q)) := by
  have y := (gateReturn (epoch p q w l)).1 0 (Nat.zero_le _)
  have e : 0=rate p q*(stepsToZero p q w-j) ↔ j=stepsToZero p q w := by
    have : 0<rate p q := by cases p <;> cases q <;> decide
    rw [eq_comm,Nat.mul_eq_zero]
    omega
  dsimp only [stamp]
  unfold flag nand both at y
  rw [show decide (0=rate p q*(stepsToZero p q w-j))=decide (j=stepsToZero p q w) by
    rw [decide_eq_decide];exact e] at y
  simp only [Nat.mul_zero,Nat.add_zero,←Ruler.add] at y
  simp only [Ruler.frame] at y
  rw [show 6+7333*j+1019=1025+7333*j by omega,
      show 6+7333*j+3756=1025+7333*j+2737 by omega,
      show 6+7333*j+4329=1025+7333*j+3310 by omega,
      show (-↑(2+7333*j+1492:Nat):Int)+↑(1025+7333*j:Nat)= -469 by omega,
      show (1:Int)-↑(2+7333*j+5127:Nat)+↑(1025+7333*j+2737:Nat)= -1366 by omega,
      show (1:Int)-↑(2+7333*j+5890:Nat)+↑(1025+7333*j+3310:Nat)= -1556 by omega] at y
  exact y

theorem depleted (p q : Bool) (w : List Bool) :
    Machine (frame (board p q w) (6+7333*stepsToZero p q w))
      (2+7333*stepsToZero p q w) 0 (stock p q) := by
  have y := epoch p q w (Nat.le_refl _)
  rw [Nat.sub_self,Nat.mul_zero] at y
  exact y

/-- On the same orbit even after depletion, with no assumption about
how many more instructions will be executed. -/
theorem continueAfter (p q : Bool) (w : List Bool) (i : Nat) :
    let j := stepsToZero p q w
    let x := board p q w
    let z := run x (stamp j+3310) (-1556)
    Machine (frame x (6+7333*j+5390*i)) (2+7333*j+7333*i) (z.toNat*i) (stock p q) := by
  obtain ⟨f,_,g⟩ := spentHere p q w (Nat.le_refl _)
  have y := perpetual (depleted p q w) i
  obtain ⟨a,b,c,_⟩ := schedule p q
  rw [←Ruler.add,Nat.zero_add,a,b,c] at y
  dsimp only
  rw [g,f,decide_eq_true rfl,Bool.true_and]
  exact y

theorem common (p q : Bool) :
    ∃l : Int,∃r : Nat,0<r ∧ ∀w,
      (∀i≤l,board p q w i=board p q [true] i ∧ board p q w (i-r)=board p q w i) ∧
      ∀i : Int,19+↑(715*(pins w).length:Nat)≤i → board p q w i=Wall.eastern 0 i := by
  have c (w : List Bool) (i : Int) (l : i≤ -2) : board p q w i=board p q [true] i := by
    rw [board,board,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l]
  have u : time (direct p q)+29*67=width (direct p q) := by
    obtain ⟨_,a,b,_⟩ := schedule p q
    omega
  have f : 67≤rate p q*stepsToZero p q [true]+cost (direct p q) true := by
    cases p <;> cases q <;> decide
  obtain ⟨b,r,h,_,e⟩ := periodic u (init p q [true]) f
  refine ⟨-↑(2+width (direct p q):Nat)-↑b,r,h,
    fun w => ⟨?_,Wall.rightFrom _ _ (pinLength w)⟩⟩
  intro i y
  exact ⟨c w i (by omega),(c w (i-r) (by omega)).trans ((e i y).trans (c w i (by omega)).symm)⟩

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
