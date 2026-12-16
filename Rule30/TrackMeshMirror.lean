import Rule30.TrackMeshLag

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

def scout (n : Nat) := (n+4)/5
def slow (n : Nat) := n/15

theorem speed (n : Nat) :
    scout (n+1)=scout n+(if n%5=0 then 1 else 0) ∧
    slow (n+1)=slow n+(if n%15=14 then 1 else 0) := by
  unfold scout slow
  constructor <;> split <;> omega

/-- First reply starts the scout. Second reply starts the unit pursuer.
The first contact installs a mirror at range x. -/
def Meet (U V m x : Nat) :=
  First (fun n => scout (n-U)=n-V) V m ∧ x=m-V

/-- The slow particle was emitted when the write started. Once at
the mirror it comes back to the waiting station at unit speed. -/
def Visit (A m x t : Nat) :=
  ∃k,First (fun n => slow (n-A)=x) A k ∧ m<k ∧ t=k+x

variable {A U V m x t y d : Nat}

theorem catchUp (e : V=U+4*x) : Meet U V (V+x) x := by
  refine ⟨⟨by omega,?_,?_⟩,by omega⟩
  · unfold scout;omega
  intro i a b;unfold scout;omega

theorem Meet.unique (g : Meet U V m x) (h : Meet U V y d) : m=y ∧ x=d := by
  have := g.1.unique h.1
  obtain ⟨_,_⟩ := g
  obtain ⟨_,_⟩ := h
  omega

theorem slowReturn (l : m<A+15*x) : Visit A m x (A+16*x) := by
  refine ⟨_,⟨?_,?_,?_⟩,l,by omega⟩
  · omega
  · unfold slow;omega
  intro i a b;unfold slow;omega

theorem Visit.unique (g : Visit A m x t) (h : Visit A m x d) : t=d := by
  obtain ⟨i,z,_,e⟩ := g
  obtain ⟨j,w,_,f⟩ := h
  have := z.unique w;omega

end Rule30.TrackMesh
