import Rule30.TrackNextWire

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackCable (Line Ready Timer Arrival UnitState Aligned Boot Regular divide atSite)

def Pop (p : Wire) (L : Line) (s : Nat) (b : Bool) (d : Nat) :=
  b=(p s).high ∧ ∃i,First L (s+1) i ∧
    (if b then d=i else ∃m,First L (i+1) m ∧ First L (m+1) d)

variable {p : Wire} {L : Line} {s d e : Nat} {b y : Bool}

theorem Pop.unique (v : Pop p L s b d) (w : Pop p L s y e) :
    b=y ∧ d=e := by
  obtain ⟨x,i,f,z⟩ := v
  obtain ⟨o,j,l,g⟩ := w
  have := f.unique l;subst j
  have a := x.trans o.symm;clear o;subst y
  refine ⟨rfl,?_⟩
  cases b
  · obtain ⟨_,z,f⟩ := z
    obtain ⟨_,g,l⟩ := g
    have := z.unique g;subst_vars
    exact f.unique l
  simp only [if_true] at z g
  exact z.trans g.symm

variable {u : Word} (h : u≠[]) {j : Nat} {v : Word}

include h in
theorem selected (g : Regular L u j s) (m : j%3=0) (e : epoch u+s=launch j (b::v)) :
    ∃d,Pop (code u) L s b d ∧ s<d ∧ epoch u+d=launch (j+3) v ∧
      Regular (divide L d) u (j+3) d := by
  obtain ⟨d,⟨i,l,_,q⟩,z⟩ := TrackCable.selected h g m e
  exact ⟨d,⟨(decision e).symm,i,l,q⟩,z⟩

include h in
theorem ready {start k n : Nat} :
    Ready start k (code u) L s v n b ↔ Ready start k (TrackCable.code u) L s v n b := by
  have g : Arrival (code u) L=Arrival (TrackCable.code u) L := by
    funext t;unfold Arrival;rw [sameFresh h]
  unfold Ready Timer;rw [g,sameFresh h]

end Rule30.TrackNext
