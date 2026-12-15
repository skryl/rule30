import Rule30.TwoSixValveDualPulseTrigger

/-!
The one-tick warning and decision refer to the same last request.
The six three-site neighborhoods and the older clock suffice for
the warning. A separate raw Rule 30 cell supplies the branch.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Line Port First Machine)
variable {m : Nat} {s : Board} {b : Port} {z : Line} {p : Table m} {c : Ray.State m}
variable {u v : Machine m} {lag value n : Nat} {a : Log.Entry m}

def Warning (X : History) (b : Port) (z : Line) (lag value t : Nat) :=
  First (trigger X z b (Log.target value)) (Track.launch b z lag-1) (t-1)

theorem warning (h : Calibrated s) (g : Encodes s v a) (l : 3≤v.digits)
    (e : Last s v.port b z lag value) (p : Table m) :
    Warning (actual s) b z lag value v.port.now ∧
    Warning (altered s p v z 1) b z lag value v.port.now := by
  have k : 0<Track.launch b z lag := by unfold Track.launch;omega
  have f := aperture g e p (d:=1) (by omega)
  exact ⟨ahead k e.first,early h e.found f k e.first⟩

theorem online (h : Calibrated s) (r : Head s) (g : Reach s p c (n+2) v) :
    ∃ u b z lag value, Reach s p c (n+1) u ∧ Dispatch s p u v ∧
      Effect s p u v 1 b z lag value ∧
      Warning (actual s) b z lag value v.port.now ∧
      Warning (altered s p v z 1) b z lag value v.port.now := by
  have a := length h r g
  obtain ⟨_,_,_,_,_,y,t,e⟩ := any_delay h r g (d:=1) (by omega)
  exact ⟨_,_,_,_,_,y,t,e,warning h (represented h r g) (by omega) e.request p⟩

theorem delivered (s : Board) (p : Table m) (v : Machine m) (z : Line) (l : 0<v.port.now) :
    let j := z.sites (index p v)
    let x := actual s (v.port.now-1)
    actual s v.port.now j=localBit x j ∧
    altered s p v z 1 v.port.now j=localBit (flip x j) j := by
  dsimp only
  constructor
  · unfold actual
    rw [←one,Nat.sub_add_cancel l]
  unfold altered
  conv =>
    lhs
    arg 4
    rw [show v.port.now=v.port.now-1+1 by omega]
  rw [follows,at_time,one _ 0 _,Ruler.origin]

end Rule30.Two.Six.Valve.Dual.Pulse
