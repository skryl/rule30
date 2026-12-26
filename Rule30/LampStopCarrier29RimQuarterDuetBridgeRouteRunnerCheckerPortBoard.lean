import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortJoint

/-! Place the threshold at a requested physical site. The later or
earlier four digits of the full sum remain on their original rays. -/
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
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

variable {x : Row} {n m : Nat} {p q : Bool} {s : RingScan.Tape}

def shift (w : List Bool) (r : Int) := mark w-r
def target (y : Row) (r : Int) : RingScan.Tape := fun i => y (r-↑i-1)
def mount (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :=
  Sensor.translate (row w j p q (target y r)) (shift w r)
def atGate (w : List Bool) (j : Nat) (r : Int) : Int := ↑(probe w j)-5891-shift w r
def register (w : List Bool) (j : Nat) (r : Int) (x : Row) :=
  run x (probe w j) (atGate w j r)
def position (w : List Bool) (j : Nat) (b : Bool) (r : Int) : Int :=
  ↑(origin w+stamp (count w j) b:Nat)-18986-shift w r

theorem configured (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :
    let x := mount w j p q r y
    let a := register w j r x
    let m := count w j
    a=(p&&q) ∧
    run x (event w) r=high m a ∧
    ∀i<r,run x (event w) i=y i := by
  have h := execute w j p q (target y r)
  dsimp only at h ⊢
  rw [register,atGate,mount,Sensor.move,Int.sub_add_cancel,Sensor.move,shift,
    show r+(mark w-r)=mark w by omega]
  refine ⟨h.1,h.2.2.1,?_⟩
  intro i l
  have g := congrFun h.2.2.2 (r-i-1).toNat
  change frame _ _ (-↑(18987+(r-i-1).toNat:Nat))=target y r (r-i-1).toNat at g
  rw [Ruler.frame,target,show r-↑(r-i-1).toNat-1=i by omega] at g
  rw [Sensor.move,show i+(mark w-r)= -↑(18987+(r-i-1).toNat:Nat)+↑(event w) by unfold mark;omega]
  exact g

theorem output (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :
    let x := mount w j p q r y
    let a := register w j r x
    let m := count w j
    let z := m+a.toNat
    let t := origin w+stamp m a
    let u := position w j a r
    run x t (u+6)=low z ∧
    run x t (u+5)=upper z ∧
    run x t (u+3)=third z ∧
    run x t u=low (z/8) := by
  have h := (execute w j p q (target y r)).2.1
  let a := command w j (row w j p q (target y r))
  have e := bits (count w j) a
  change ∀i<13,frame _ _ (-↑(18974+i:Nat))=(result (count w j) a).testBit i at h
  rw [←h 6 (by decide),←h 7 (by decide),←h 9 (by decide),←h 12 (by decide)] at e
  have g : register w j r (mount w j p q r y)=a := by
    rw [register,atGate,mount,Sensor.move,Int.sub_add_cancel]
    rfl
  dsimp only
  rw [g]
  simp only [mount,position,Sensor.move]
  simp only [Ruler.frame] at e
  dsimp only [a] at e ⊢
  refine ⟨?_,?_,?_,?_⟩
  · refine Eq.trans ?_ e.1;congr 1;omega
  · refine Eq.trans ?_ e.2.1;congr 1;omega
  · refine Eq.trans ?_ e.2.2.1;congr 1;omega
  refine Eq.trans ?_ e.2.2.2;congr 1;omega

theorem sameSize {w v : List Bool} (h : w.length=v.length) :
    (pins w).length=(pins v).length := by simp [pins,Rim.width,h]

theorem shared {w v : List Bool} (h : w.length=v.length) (j k : Nat)
    (p q : Bool) (r : Int) (y : Row) (i : Int) (l : i+shift w r≤ -2) :
    mount w j p q r y i=mount v k p q r y i := by
  have e : shift w r=shift v r := by unfold shift mark event origin;rw [sameSize h]
  rw [mount,mount,Sensor.translate,Sensor.translate,←e,row,row,Wall.startFrom,Wall.startFrom,
    if_pos l,if_pos l,sameSize h]

theorem east (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) (i : Int)
    (l : 19+↑(715*(slots w j).length:Nat)≤i+shift w r) :
    mount w j p q r y i=Wall.eastern 0 (i+shift w r) := by
  have e : (pins w).length%7=0 := by simp [pins,Rim.width];omega
  rw [mount,Sensor.translate,row,
    Wall.rightFrom (j:=11*j) _ _ (by simp [slots];omega) _ l,Wall.eastern,Wall.eastern]
  rw [show (i+shift w r-↑(715*(pins w).length:Nat)+1)%35=
    (i+shift w r-↑(715*0:Nat)+1)%35 by omega]

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
