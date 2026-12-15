import Rule30.TwoSixValveDualPulseClock

/-!
The same edited branch with the original divider-based
arrival schedule. The two clocks receive identical raw
observations up to and including the decision.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Line Port First Machine)
open Learn (project)
variable {m : Nat}

def Divided (X : History) (b : Port) (z : Line) (lag value t : Nat) :=
  scheduled X (project z) (Learn.strip b) lag (Track.launch b z lag) ∧
  First (contacts X (project z) (Learn.strip b) (Log.target value))
    (Track.launch b z lag) t

variable {s : Board} {b : Port} {z : Line} {p : Table m} {c : Ray.State m}
variable {u v : Machine m} {lag value n d : Nat} {a : Log.Entry m}

theorem dividers (e : Effect s p u v d b z lag value)
    (g : Encodes s v a) (l : 2*d+7<3*v.digits) :
    Divided (actual s) b z lag value v.port.now ∧
    Divided (altered s p v z d) b z lag value v.port.now := by
  have h := e.valid
  have f := e.request.found
  have k := e.request.first
  have x := layout g
  have y := e.request.width
  have i : 2*d+index p v+2<b.width := by unfold index;split <;> omega
  exact ⟨⟨Learn.position_launch h f (by decide) lag,
    (Learn.position_first h f (by decide)).mpr k⟩,phases h f i k.1,aligned h f i k⟩

theorem repeated (h : Calibrated s) (r : Head s) (g : Reach s p c (n+3) v)
    (l : d≤n+2) :
    ∃ u b z lag value, Reach s p c (n+2) u ∧ Dispatch s p u v ∧
      Effect s p u v d b z lag value ∧
      Divided (actual s) b z lag value v.port.now ∧
      Divided (altered s p v z d) b z lag value v.port.now := by
  have a := length h r g
  obtain ⟨_,_,_,_,_,y,t,e⟩ := any_delay h r g l
  exact ⟨_,_,_,_,_,y,t,e,dividers e (represented h r g) (by omega)⟩

end Rule30.Two.Six.Valve.Dual.Pulse
