import Rule30.TrackMeshFixed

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

variable {u : Word} (h : u≠[]) {a q n : Nat} {w : Word}

include h in
/-- The second reply is already back before the timer finishes.
Any leftover search flag at a shallower site can never encounter
a future fresh event. At every farther site, cancellation precedes
every subsequent query, even if the old wake still exists farther out. -/
theorem rearm (v : Timer (place u) a q w n) :
    ∃r d s,Armed (place u) a q r d ∧ First (Pass (place u) d) (r+1) s ∧
      stamp s d+(d-q)<stamp n q ∧
      (∀t e,n≤t → e≤d → ¬New (place u) t e) ∧
      (∀t e,n≤t → d<e → stamp r d+(e-d)<stamp t e) := by
  obtain ⟨U,V,m,x,t,c,g,z,y⟩ := v
  have l := c.order
  obtain ⟨r,d,s,j,f,_,k⟩ := c
  have p := g.1.1
  obtain ⟨_,_,_,_⟩ := z
  have b := y.exact
  have e : stamp s d+(d-q)<stamp n q := by omega
  have z := f.1
  have o := j.1.1
  have x : r<n := by unfold stamp at e;omega
  refine ⟨r,d,s,j,f,e,?_,?_⟩
  · intro t i u v w
    have := forward h j.1.2.2 w (by omega)
    omega
  intro t i u v
  exact before (by omega) (by omega)

/-- A stop is detected after the final command and its inward
transmission. Both crossings are at whole generations. -/
theorem finalTime {n T : Nat} (z : Cross (place u) (stamp n q+q) T) :
    T%2=0 ∧ T/2=2*n+2*q+(place u).origin.toNat := by
  have := (crossing u (by unfold stamp;omega)).mp z
  unfold stamp at this;omega

end Rule30.TrackMesh
