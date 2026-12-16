import Rule30.TrackMeshTime

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

variable {B : Board} {s f a t m : Nat} {b : Bool}

/-- The marker leaves f on the first arrival. It travels with
the sweep to the next occupied depth z. A low waits there for
the next arrival. In either case the last step moves only outward. -/
theorem itinerary (v : Choose B s f a b t m) :
    ∃z,TrackStation.Next B a f z ∧ f<z ∧ z≤m ∧
      stamp s f<stamp a f ∧ stamp a f+(z-f)=stamp a z ∧
      (if b then t=a else stamp a z<stamp t z ∧ First (Pass B z) (a+1) t) ∧
      stamp t z+(m-z)=stamp t m := by
  obtain ⟨l,⟨z,g,w,_,y⟩,e⟩ := v
  have x : f<z := g.1
  have q : z≤m := by
    split at y
    · subst t;exact e.admit.mp w
    exact e.admit.mp y.2.1
  have := l.1
  refine ⟨z,g,x,q,by unfold stamp;omega,outward _ _ _ (Nat.le_of_lt x),?_,outward _ _ _ q⟩
  split at y <;> rename_i j
  · rw [if_pos j];exact y
  rw [if_neg j]
  have := y.1
  exact ⟨by unfold stamp;omega,y⟩

theorem moves (v : Choose B s f a b t m) : f<m ∧ stamp s f<stamp t m := by
  obtain ⟨z,_,x,y,_⟩ := itinerary v
  have := v.order
  unfold stamp
  omega

end Rule30.TrackMesh
