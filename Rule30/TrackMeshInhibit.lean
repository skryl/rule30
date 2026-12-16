import Rule30.TrackMeshRearm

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

variable {B : Board} {a q r d : Nat}

/-- Every inhibited offer has an actual earlier emitter. It is
unnecessary to transmit cancellations from suppressed offers. -/
theorem chain (v : Offer B a q r d) :
    Armed B a q r d ∨
    ∃s e,Armed B a q s e ∧ e<d ∧ stamp s e+(d-e)<stamp r d := by
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    by_cases g : Armed B a q r d
    · exact .inl g
    have x : ∃s e,Offer B a q s e ∧ e<d ∧ stamp s e+(d-e)<stamp r d := by
      apply Classical.byContradiction
      intro h
      exact g ⟨v,fun s e z l w => h ⟨s,e,z,l,w⟩⟩
    obtain ⟨s,e,z,l,w⟩ := x
    rcases ih e l z with b|⟨t,i,b,y,k⟩
    · exact .inr ⟨s,e,b,l,w⟩
    exact .inr ⟨t,i,b,by omega,by omega⟩

/-- Only a cancellation already delivered at this site can inhibit
the local transition. This equivalence does not require an encoding. -/
theorem localFire :
    Armed B a q r d ↔ Offer B a q r d ∧
      ∀s e,Armed B a q s e → e<d → ¬stamp s e+(d-e)<stamp r d := by
  constructor
  · exact fun w => ⟨w.1,fun s e z => w.2 s e z.1⟩
  rintro ⟨v,g⟩
  rcases chain v with z|⟨s,e,b,l,y⟩
  · exact z
  exact False.elim (g _ _ b l y)

end Rule30.TrackMesh
