import Rule30.TrackMeshCycle

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)
open TrackStation (Aligned State start)

variable {B : Board} {U V a q n : Nat} {w : Word}

theorem Replies.order (g : Replies B a q U V) :
    stamp a q≤U ∧ U<V := by
  obtain ⟨r,d,s,⟨f,_⟩,y,x,z⟩ := g
  have l := f.2.1
  have := y.1
  unfold stamp at *;omega

theorem Timer.order (g : Timer B a q w n) : stamp a q<stamp n q := by
  obtain ⟨U,V,m,x,t,v,c,⟨i,_,l,e⟩,r⟩ := g
  have := v.order
  have := c.1.1
  have := r.exact
  omega

theorem Ready.order {z : Bool} (g : Ready B w a q n z) :
    stamp a q≤stamp n q := by
  unfold Ready at g
  split at g
  · rw [g.1];exact Nat.le_refl _
  exact Nat.le_of_lt g.1.order

variable {P : CTS.Program} {s : Nat} {k r : State P}

/-- The entire front, wake, reply and timer protocol finishes before
the next choice. In particular, two writes never share a timer. -/
theorem Cycle.order (e : Cycle B s k n r) :
    k.mark<r.mark ∧ stamp s k.mark<stamp n r.mark := by
  obtain ⟨_,_,i,b,t,y,w⟩ := e
  obtain ⟨l,g⟩ := moves y
  refine ⟨l,?_⟩
  exact Nat.lt_of_lt_of_le g w.order

/-- A completed timer advances the same depth by a whole number
of input periods. Its last reply leaves the marker set for the next
strictly later sweep. -/
theorem Cycle.logical (e : Cycle B s k n r) : s<n := by
  obtain ⟨_,_,i,b,t,y,w⟩ := e
  have := y.order
  have v := w.order
  unfold stamp at v;omega

end Rule30.TrackMesh
