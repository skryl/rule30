import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerPanel

/-! An explicit linear table on two fixed exteriors.
All queries occur at two sites on a fixed grid. The absolute
clock of the first hit depends on the input popcount. The two
subsequent physical operations have fixed offsets from the hit. -/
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
set_option maxRecDepth 2800
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

namespace Station
abbrev Records := List (Bool × Bool)

def slots (w : List Bool) :=
  List.replicate (272*w.length) true ++ copies 1577 w ++ List.replicate (384*w.length) false

def stock (z : Records) (m : Nat) : Table := fun i =>
  if i<24*m then (false,false) else z[i-24*m]?.getD (false,false)

def blank : Table := fun _ => (false,false)
def index (w : List Bool) := 24*w.length+w.count true
def board (z : Records) (w : List Bool) :=
  seed false (slots w) (panel.stock (program (stock z w.length)))

theorem length (w : List Bool) : (slots w).length=203*(11*w.length) := by
  simp only [slots,List.length_append,Rim.width,List.length_replicate]
  omega

theorem weight (w : List Bool) :
    1577*index w=3416*(11*w.length)+(slots w).count true := by
  simp [index,slots,List.count_append,List.count_replicate,Rim.tally]
  omega

theorem east (z : Records) (w : List Bool) (i : Int) (e : 19+↑(1596595*w.length:Nat)≤i) :
    board z w i=Wall.eastern 0 i :=
  right false _ (length w) _ (by rw [length];omega)

theorem blankPeriod (u v : Nat) (h : u%5=v%5) : program blank u=program blank v := by
  unfold program blank
  rw [h]

theorem stripeAt (u v : Nat) (h : u%36076=v%36076) (e : u/36076%5=v/36076%5) :
    panel.stock (program blank) u=panel.stock (program blank) v := by
  rw [Form.stock,Form.stock,show panel.width=36076 by rfl,h,blankPeriod _ _ e]

theorem stripe (i : Nat) :
    panel.stock (program blank) (i+180380)=panel.stock (program blank) i :=
  stripeAt _ _ (by omega) (by omega)

theorem west (z : Records) (w : List Bool) (i : Int)
    (e : i≤ -2077-↑(180380*(24*w.length+z.length):Nat)) :
    board z w i=panel.stock (program blank) (-i-2077).toNat := by
  let k := (-i-2077).toNat
  have h : board z w i=panel.stock (program (stock z w.length)) k := by
    have u := congrFun (seedWest false (slots w) (panel.stock (program (stock z w.length)))).2 k
    change board z w (-↑(2077+k:Nat))=_ at u
    rw [show (-↑(2077+k:Nat):Int)=i by unfold k;omega] at u
    exact u
  rw [h,Form.stock,Form.stock,show panel.width=36076 by rfl]
  have f : stock z w.length (k/36076/5)=(false,false) := by
    rw [stock,if_neg (by unfold k;omega),List.getElem?_eq_none (by unfold k;omega)]
    rfl
  change wire (panel.ops (program (stock z w.length) (k/36076))) 9 (fun _ => false)
    (k%36076)=wire (panel.ops (program blank (k/36076))) 9 (fun _ => false) (k%36076)
  rw [program,program,f]
  rfl

theorem stationary (w : List Bool) (z : Records) (h : w.count true<z.length) :
    let x := board z w
    let j := 5*index w
    let d := z[w.count true]
    (∀i<j,sample x i=cold) ∧ sample x j≠cold ∧
      run x (tick j) (-606)=true ∧ run x (tick j+573) (-796)=(!d.1) ∧
      run x (tick j+54600) (-18921)=(!(d.1&&d.2)) := by
  have e : stock z w.length (index w)=z[w.count true] := by
    rw [stock,index,if_neg (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem h]
    rfl
  have y := nand (stock z w.length) (length w) (weight w)
  dsimp only at y
  rw [e] at y
  exact y

end Station

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
