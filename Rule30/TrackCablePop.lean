import Rule30.TrackCableDivide

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

abbrev Wire := Nat → Message

def Pop (p : Wire) (L : Line) (s : Nat) (b : Bool) (d : Nat) :=
  ∃i,First L (s+1) i ∧ b=(p i).high ∧
    (if b then d=i else ∃m,First L (i+1) m ∧ First L (m+1) d)

variable {p : Wire} {L : Line} {s d e : Nat} {b y : Bool}

theorem Pop.unique (v : Pop p L s b d) (w : Pop p L s y e) :
    b=y ∧ d=e := by
  obtain ⟨i,f,x,z⟩ := v
  obtain ⟨j,l,o,g⟩ := w
  have := f.unique l;subst j
  have := x.trans o.symm;clear o;subst y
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
  have z := Nat.two_pow_pos j
  have p := Queue.aligned j (b::v)
  rw [←e] at p
  have q := (measured e).2.2
  rw [choice,(measured e).1] at q
  have w := Queue.aligned (j+3) v
  rw [←q] at w
  refine ⟨_,⟨_,g.again (Nat.le_refl _) p,(decision h m e).symm,?_⟩,?_,q,
    g.divided (by split <;> omega) w⟩
  · split
    · rfl
    refine ⟨s+2^j+2^j,?_,?_⟩
    · exact g.again (by omega) (by rw [←Nat.add_assoc];exact Nat.dvd_add p (Nat.dvd_refl _))
    rw [show s+3*2^j=s+2^j+2^j+2^j by omega]
    apply g.again (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact Nat.dvd_add (Nat.dvd_add p (Nat.dvd_refl _)) (Nat.dvd_refl _)
  split <;> omega

end Rule30.TrackCable
