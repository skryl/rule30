import Rule30.TrackMeshFront

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

def New (B : Board) (r d : Nat) := EndAt B r d ∧ ¬Known B r d

/-- A wake starts at q and moves outward. Every eligible local
offer requires that the wake has arrived. An outward cancellation
from a nearer eligible event inhibits all farther offers it precedes. -/
def Offer (B : Board) (a q r d : Nat) :=
  q≤d ∧ stamp a q+(d-q)≤stamp r d ∧ New B r d

def Armed (B : Board) (a q r d : Nat) :=
  Offer B a q r d ∧ ∀s e,Offer B a q s e → e<d → ¬stamp s e+(d-e)<stamp r d

variable {B : Board} {a q r d s e : Nat}

theorem Offer.later (f : Offer B a q r d) : a≤r := by
  obtain ⟨l,z,_⟩ := f
  rw [outward _ _ _ l] at z
  unfold stamp at z;omega

variable {u : Word} (h : u≠[])

include h in
theorem forward (v : New (place u) r d) (w : New (place u) s e) (l : r<s) : d<e := by
  have y := ((TrackStation.fresh h).mp ⟨e,w⟩).2 r l
  have f := (TrackStation.exactEnd ..).mp v.1
  have g := (TrackStation.exactEnd ..).mp w.1
  rw [reading,reading,index,index,TrackRay.tap,TrackRay.tap] at y
  unfold TrackRay.length at f g
  omega

include h in
/-- Exactly one cancellation source. Subsequent eligible sites
receive its cancellation before their own first possible emission. -/
theorem cancel (f : Offer (place u) a q r d)
    (l : First (Fresh (place u)) a r) (g : Offer (place u) a q s e) :
    (r=s ∧ d=e) ∨ (d<e ∧ stamp r d+(e-d)<stamp s e) := by
  rcases Nat.lt_trichotomy r s with z|z|z
  · have b := forward h f.2.2 g.2.2 z
    exact .inr ⟨b,before z (Nat.le_of_lt b)⟩
  · subst s
    exact .inl ⟨rfl,First.unique f.2.2.1 g.2.2.1⟩
  exact False.elim (l.2.2 _ g.later z ⟨_,g.2.2⟩)

include h in
theorem winner (f : Offer (place u) a q r d) (l : First (Fresh (place u)) a r) :
    Armed (place u) a q s e ↔ s=r ∧ e=d := by
  constructor
  · rintro ⟨g,w⟩
    rcases cancel h f l g with z|z
    · exact ⟨z.1.symm,z.2.symm⟩
    exact False.elim (w r d f z.1 z.2)
  rintro ⟨rfl,rfl⟩
  refine ⟨f,?_⟩
  intro i j g y
  have := cancel h f l g
  omega

end Rule30.TrackMesh
