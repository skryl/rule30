import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortLoad

/-! Offset installation on fixed zero and thirty-five backgrounds.
Count and offset remain independent of the physical AND. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

variable {p q : Bool} {d : Nat} {x : Row}

def row (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :=
  Wall.startFrom (pins w).length (inlet d p q s) (slots w j)
def boot (d : Nat) (w : List Bool) := origin w+(costT d+976)
def event (d : Nat) (w : List Bool) := boot d w+465
def tick (d : Nat) (w : List Bool) (j : Nat) (a : Bool) :=
  boot d w+(453+lag d (count w j) a+4)
def width (d : Nat) := 2+depth d+2019
def ray (d : Nat) := width d+12
def mark (d : Nat) (w : List Bool) : Int := ↑(event d w)-↑(ray d)
def site (d : Nat) (w : List Bool) (j : Nat) (a : Bool) : Int :=
  ↑(tick d w j a)-↑(ray d)
theorem start (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :
    Machine (frame (row d w j p q s) (origin w)) 2 (88*count w j) (inlet d p q s) := by
  have e := Wall.launchFrom (L:=(pins w).length) (j:=11*j) (inlet d p q s) (slots w j)
    (by simp [slots];omega)
  rw [show (slots w j).count true=88*w.count true by
    simp [slots,pins,Rim.tally,List.count_append,List.count_replicate],
    show 3416*(11*j)+88*w.count true=88*count w j by unfold count;omega] at e
  exact e


attribute [local irreducible] Rule30.run Ruler.frame

theorem execute (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (s : RingScan.Tape) :
    let x := row d w j p q s
    let a := command w j x
    let m := count w j
    let b := tick d w j a
    a=(p&&q) ∧ ALU.Bus (run x b) (site d w j a) (shadow d m a) a ∧
    run x (event d w) (mark d w)=high m a ∧ West (frame x (event d w)) (ray d+1)=s := by
  have h := dual (start d w j p q s)
  dsimp only at h ⊢
  have u : both (frame (row d w j p q s) (origin w)) 2 (88*count w j)=
      command w j (row d w j p q s) := by
    rw [both,←Ruler.add,Ruler.frame,command,probe]
    congr 1
  rw [u,←Ruler.add,←Ruler.add,←Nat.add_assoc (origin w) (costT d+976),←Nat.add_assoc (origin w) (costT d+976)] at h
  have z := h.2.2.1
  rw [Ruler.frame,Int.add_comm] at z
  refine ⟨h.1,?_,?_,h.2.2.2⟩
  · intro i l
    have e := h.2.1 i l
    change frame (row d w j p q s) _ (-↑(width d+i:Nat))=_ at e
    rw [Ruler.frame] at e
    refine Eq.trans ?_ e
    congr 1
    unfold site tick boot ray
    omega
  rw [mark,Int.sub_eq_add_neg]
  exact z

def board (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) : Row :=
  fun i => if i< -↑(ray d) then false else row d w j p q (fun _ => false) i

theorem finite (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    (∀i< -↑(ray d),board d w j p q i=false) ∧
    (∀i : Int,19+↑(715*(slots w j).length:Nat)≤i → board d w j p q i=Wall.eastern 0 i) := by
  refine ⟨fun _ e => if_pos e,?_⟩
  intro i l
  have e : (pins w).length%7=0 := by simp [pins,Rim.width];omega
  rw [board,if_neg (by omega),row,
    Wall.rightFrom (j:=11*j) _ _ (by simp [slots];omega) _ l,Wall.eastern,Wall.eastern]
  rw [show (i-↑(715*(pins w).length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem physical (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    let x := board d w j p q
    let a := command w j x
    let m := count w j
    let b := tick d w j a
    a=(p&&q) ∧ ALU.Bus (run x b) (site d w j a) (shadow d m a) a ∧
    run x (event d w) (mark d w)=high m a := by
  let y := row d w j p q (fun _ => false)
  have h := execute d w j p q (fun _ => false)
  have e (t : Nat) (i : Int) (l : ↑t-↑(ray d)≤i) :
      run (board d w j p q) t i=run y t i := by
    apply light_cone
    intro k lo hi
    exact if_neg (by omega)
  have g : command w j (board d w j p q)=command w j y :=
    e _ _ (by unfold ray width depth;omega)
  dsimp only at h ⊢
  rw [g]
  refine ⟨h.1,?_,(e _ _ (Int.le_refl _)).trans h.2.2.1⟩
  intro i l
  exact (e _ _ (by unfold site;omega)).trans (h.2.1 i l)

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
