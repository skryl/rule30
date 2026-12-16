import Rule30.TrackCablePair

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

variable {start k : Nat} {p : Wire} {L : Line} {a n : Nat} {w : Word}
variable {P : CTS.Program} {q r : UnitState P}

theorem Timer.order (x : Timer start k p L a w n) : a<n := by
  obtain ⟨i,j,t,d,m,f,g,c,⟨h,_,z,y⟩,v⟩ := x
  have := f.1
  have := g.1
  have := c.1.1
  have := v.exact
  unfold atSite at *;omega

theorem Ready.order {z : Bool} (f : Ready start k p L a w n z) : a≤n := by
  unfold Ready at f
  split at f
  · omega
  exact Nat.le_of_lt f.1.order

theorem Pop.order {z : Bool} (f : Pop p L a z n) : a<n := by
  obtain ⟨_,g,_,x⟩ := f
  have := g.1
  split at x
  · omega
  obtain ⟨_,e,t⟩ := x
  have := e.1
  have := t.1
  omega

theorem Cycle.order (g : Cycle start k p a q n r) :
    a<n ∧ atSite start k a+1<atSite start (k+1) n := by
  obtain ⟨_,_,_,_,f,_,v⟩ := g
  have := f.order
  have := v.order
  unfold atSite;omega

/-- A westbound continuation carries at most one finished packet.
At any common site, successive arrivals differ by two generations. -/
theorem spacing (u : Word) (a : Nat) : date u (a+1)=date u a+2 := by
  unfold date;omega

end Rule30.TrackCable
