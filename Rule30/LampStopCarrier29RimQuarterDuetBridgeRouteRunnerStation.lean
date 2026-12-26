import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerLoop

/-! Keeping a live header while consuming a residual
distance to two fixed cells. This receiver samples at a fixed
period. It is distinct from the all-time stationary dock. -/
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
set_option maxRecDepth 2500
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
namespace Station

def panel : Form where
  ops b := .write b :: (List.replicate 28 (.write true) ++ List.replicate 29 .charge)
  width := 36076
  base := 26593
  delta := 841
  pos := by decide
  shape := by decide +kernel
  phase := by decide +kernel
  output := by decide +kernel
  time := by decide +kernel

def address (v : RingScan.Tape) (a : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => address v a j+(327-29*(bit v a (j+1)).toNat)

def tick (j : Nat) := 1470+36076*j
def ray (j : Nat) := 2077+36076*j
def sample (x : Row) (j : Nat) :=
  triple (run x (tick j) (-605)) (run x (tick j) (-606))

variable {x : Row} {v : RingScan.Tape} {a : Bool} {i j m : Nat} {w : List Bool}

theorem balance (v : RingScan.Tape) (a : Bool) (j : Nat) :
    address v a j+29*total v a j=327*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [address,total]
    cases bit v a (j+1) <;> simp <;> omega

theorem order (h : i<j) : address v a i<address v a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : (bit v a (j+1)).toNat≤1 := by cases bit v a (j+1) <;> decide
    rw [address]
    by_cases f : i=j
    · subst i;omega
    have := ih (by omega);omega

theorem residual (l : w.length=203*m) (h : address v a j≤3416*m+w.count true) :
    Pair.Signal (seed a w (panel.stock v)) (ray j) 9
      (tick j+29*(3416*m+w.count true-address v a j)) (some (bit v a j)) := by
  have f := endless panel v a l j
  have e := balance v a j
  have d : panel.delay v a j=26593*j+841*total v a j := rfl
  rw [d,show 1470+29*(3416*m+w.count true)+(26593*j+841*total v a j)=
      tick j+29*(3416*m+w.count true-address v a j) by unfold tick;omega] at f
  exact f

theorem wires (x : Row) (j : Nat) : sample x j=trit x (ray j) (tick j) := by
  rw [sample,Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame]
  unfold tick ray
  congr 2 <;> omega

theorem prior (l : w.length=203*m) (h : address v a j<3416*m+w.count true) :
    sample (seed a w (panel.stock v)) j=cold := by
  rw [wires]
  apply ((residual l (Nat.le_of_lt h)).prior _ (by omega)).trans
  rw [clock_congr (show (9+tick j)%29=0%29 by unfold tick;omega)]
  rfl

theorem header (a : Bool) (w : List Bool) (v : RingScan.Tape) (j : Nat) :
    Strip (seed a w (panel.stock v)) (ray j) 763 (command (v j) 9) := by
  have h : West (seed a w (panel.stock v)) 2077=
      panel.lane v (j+1) (drop (panel.stock v) (panel.width*(j+1))) := by
    rw [(seedWest _ _ _).2,Form.lane]
    funext k
    rw [Rec.concat]
    split
    · rfl
    simp only [drop];exact congrArg (panel.stock v) (by omega)
  have z := Form.next h
  have d : panel.ops (v j)=.write (v j) :: (List.replicate 28 (.write true) ++
      List.replicate 29 .charge) := rfl
  rw [d,wire] at z
  exact (cut z).1

theorem arrival (l : w.length=203*m) (h : address v a j=3416*m+w.count true) :
    let x := seed a w (panel.stock v)
    (∀i<j,sample x i=cold) ∧ sample x j≠cold ∧ run x (tick j) (-606)=(!bit v a j) ∧
    Pair.Signal x (ray j+763) 16 (tick j+573) (some (bit v a (j+1))) ∧
    run x (tick j+573) (-796)=(!bit v a (j+1)) := by
  have f := residual l (Nat.le_of_eq h)
  rw [←h,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at f
  have g := writeAt (b:=v j) (by unfold ray;omega) f (header _ _ _ _)
  have d := f.contact
  rw [clock_congr (show (9+tick j)%29=0%29 by unfold tick;omega),
      show Carrier29.clock 0=cold by rfl] at d
  refine ⟨fun i e => prior l (Nat.lt_of_lt_of_le (order e) (Nat.le_of_eq h)),by rw [wires];exact d.2,?_,g,?_⟩
  · have z := d.1
    rw [Ruler.frame,show (1-↑(ray j):Int)+↑(tick j)= -606 by unfold tick ray;omega] at z
    exact z
  have z := g.contact.1
  rw [Ruler.frame,show (1-↑(ray j+763:Nat):Int)+↑(tick j+573:Nat)= -796 by unfold tick ray;omega] at z
  exact z

end Station

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
