import Rule30.DoubleRelayFreshHeads
import Rule30.TwoFiveTripleDigit

/-!
Four ticks before a stationary packet is complete, a one-cell
intervention can invert its first digit for either companion value.
A low companion normally needs two changes in a completed packet.
These certificates cover all five input states of either final key,
with an arbitrary row to the east and arbitrary commands to the west.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Two.Feedback Recurrent Control Rule30.Packet
open Rule30.Plan.Packed (join)
set_option Elab.async false

def key (e : Bool) : Five.Maps.Key := if e then 3 else 0
def toggleState (s : Five.State) : Five.State := [1,0,2,4,3][s.val]!
def first (e : Bool) (s : Five.State) :=
  join 1 19 (Five.Maps.first (key e)) (Five.packet s)
def second (e : Bool) (s : Five.State) := join 1 19 140453 (evolve (first e s) 13)
def data (e : Bool) (s : Five.State) := evolve (second e s) 9
def editedData (e : Bool) (s : Five.State) := data e s ^^^ (1 <<< 11)
def result (e : Bool) (s : Five.State) := toggleState (Five.Maps.applyKey (key e) s)

def width (e : Bool) (s : Five.State) := [9,8,8,8,10,8,9,10,8,12][5*e.toNat+s.val]!
def space (e : Bool) (s : Five.State) := [15,14,14,14,17,14,17,16,15,16][5*e.toNat+s.val]!
def left (e : Bool) (s : Five.State) : String :=
  ["33331","1133311","33331","33133","33331","33331","31333","33331","33313","33331"][5*e.toNat+s.val]!
def middle (e : Bool) (s : Five.State) := if e && s=2 then "11331" else "333"
def right (e : Bool) (s : Five.State) : String :=
  ["31","13","31","13","13","31","31","13","13","13"][5*e.toNat+s.val]!

set_option maxHeartbeats 3000000 in
private theorem checked (e : Bool) (s : Five.State) :
    let a := Stride.parse (left e s)
    let b := Stride.parse (middle e s)
    let c := Stride.parse (right e s)
    Stride.elapsed a=13 ∧
    Stride.checkSteps (evolve (first e s) 13) (width e s) 27 (first e s) a=true ∧
    Stride.elapsed b=9 ∧
    Stride.checkSteps (data e s) (space e s) (19+width e s) (second e s) b=true ∧
    Stride.elapsed c=4 ∧
    Stride.checkSteps (Five.packet (result e s)) 8 (space e s) (editedData e s) c=true :=
  by decide +revert +kernel

theorem packet {x y : Row} {e : Bool} {s : Five.State}
    (h : Five.Maps.Live x [key e] y s) :
    Has (run (toggle (run (frame x 1) 9) 1) 4) (-6) 8 (Five.packet (result e s)) := by
  have u := Five.Maps.safe (key e)
  rw [Five.Maps.codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at u
  obtain ⟨a,b⟩ := Five.Triple.ready h.data u.1 (y:=Dense.load [140453] y) h.base
  obtain ⟨l,g,m,t,n,v⟩ := checked e s
  have i := Stride.sound a g
  rw [l] at i
  have f : Has (frame x 1) 0 (width e s) (evolve (first e s) 13) := by
    intro j hj
    rw [i _ hj,frame]
    congr 1
    omega
  have c := (Five.Triple.ready f u.2.1 (y:=y) b).1
  have j := Stride.sound c t
  rw [m] at j
  have d := Stride.sound (Recurrent.changed j 11) v
  rw [n] at d
  exact d

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
