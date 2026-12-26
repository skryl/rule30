import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerLaunch

/-! Finite installation. The west is cut off at the
independent destination cell and the east uses a fixed absolute
period. No tally of the input is used to install the program. -/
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
variable {i m : Nat} {w : List Bool} {p q b : Bool}

def slots (i : Nat) (w : List Bool) :=
  let v := Rim.copies (2^(i+1)) w
  v ++ List.replicate ((7-v.length%7)%7) false
def boot (i : Nat) (w : List Bool) := Wall.boot (slots i w).length
def bound (i : Nat) := site i 2+tap i+1
def reference (i : Nat) (b : Bool) : RingScan.Tape :=
  fun j => if j=tap i+1 then b else Meter.seed j
def uncut (i : Nat) (w : List Bool) (p q b : Bool) :=
  Wall.startFrom (slots i w).length (feed i p q (reference i b)) (slots i w)
def row (i : Nat) (w : List Bool) (p q b : Bool) : Row := fun j =>
  if j< -↑(bound i) then false else uncut i w p q b j
def launchTime (i : Nat) (w : List Bool) := boot i w+(4329+29*budget i (w.count true))
def decision (i : Nat) (w : List Bool) (x : Row) :=
  frame x (launchTime i w) (1-↑(2+5890:Nat))
def arrival (i : Nat) (w : List Bool) (a : Bool) :=
  boot i w+flight i (w.count true) a

theorem charge (i : Nat) (w : List Bool) :
    (slots i w).count true=budget i (w.count true) := by
  simp [slots,List.count_append,List.count_replicate,Rim.tally,budget]

theorem pad (i : Nat) (w : List Bool) :
    (slots i w).length%7=0 ∧ (slots i w).length≤budget i w.length+6 := by
  simp only [slots,List.length_append,List.length_replicate,Rim.width,budget]
  omega

theorem widthBound (i : Nat) : bound i≤8874+1928*2^i := by
  have h := size i
  have d := extent i
  unfold bound site width
  omega

theorem finite (i : Nat) (w : List Bool) (p q b : Bool) :
    (∀j< -↑(bound i),row i w p q b j=false) ∧
    (∀j : Int,19+↑(715*(slots i w).length:Nat)≤j → row i w p q b j=Wall.eastern 0 j) := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro j l
  have h := (pad i w).1
  rw [row,if_neg (by omega),uncut,
    Wall.rightFrom (j:=0) _ _ (by omega) j l,Wall.eastern,Wall.eastern]
  rw [show (j-↑(715*(slots i w).length:Nat)+1)%35=(j-↑(715*0:Nat)+1)%35 by omega]

theorem uniform {v : List Bool} (e : w.length=v.length) (j : Int) (l : j≤ -2) :
    row i w p q b j=row i v p q b j := by
  have h : (slots i w).length=(slots i v).length := by simp [slots,Rim.width,e]
  rw [row,row,uncut,uncut,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l,h]

theorem preparedRow (i : Nat) (w : List Bool) (p q b : Bool) :
    Machine (frame (uncut i w p q b) (boot i w)) 2 (budget i (w.count true))
      (feed i p q (reference i b)) := by
  have h := Wall.launchFrom (L:=(slots i w).length) (j:=0)
    (feed i p q (reference i b)) (slots i w) (by omega)
  rw [Nat.mul_zero,Nat.zero_add,charge] at h
  exact h

theorem command (l : 2≤i) (w : List Bool) (p q b : Bool) :
    let x := row i w p q b
    let a := decision i w x
    let y := frame x (arrival i w a)
    a=(p&&q) ∧ Ready y (site i 2) (tap i) a (low (w.count true)) (payload y (site i 2) (tap i)) := by
  have e : ∀j≥-↑(bound i),row i w p q b j=uncut i w p q b j :=
    fun j h => if_neg (by omega)
  have g := relay l (preparedRow i w p q b) (by
    intro r d
    exact if_neg (by omega))
  have y : decision i w (row i w p q b)=
      both (frame (uncut i w p q b) (boot i w)) 2 (budget i (w.count true)) := by
    rw [decision,launchTime,both,←Ruler.add,Ruler.same e _ _ (by unfold bound site width;omega)]
  dsimp only at g ⊢
  rw [y,arrival,Ruler.add]
  refine ⟨g.1,?_⟩
  have v := g.2
  generalize both (frame (uncut i w p q b) (boot i w)) 2 (budget i (w.count true))=a at v ⊢
  have z : ∀j≥-↑(site i 2+tap i+1:Nat),
      frame (frame (row i w p q b) (boot i w)) (flight i (w.count true) a) j=
      frame (frame (uncut i w p q b) (boot i w)) (flight i (w.count true) a) j :=
    fun j d => Ruler.same (Ruler.same e (boot i w)) _ j d
  rw [payload,strip,z _ (by omega),show site i 2+(tap i+1)=site i 2+tap i+1 by omega]
  exact v.change z
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
