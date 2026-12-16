import Rule30.TrackMeshWake

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

/-- A successful site replies twice, at its first interruption and
its next passage. Both packets return inward one site per microtick. -/
def Replies (B : Board) (a q U V : Nat) :=
  ∃r d s,Armed B a q r d ∧ First (Pass B d) (r+1) s ∧
    U=stamp r d+(d-q) ∧ V=stamp s d+(d-q)

variable {u : Word} (h : u≠[]) {a j r U V : Nat} {v : Word}

include h in
theorem first (z : epoch u+a=launch j v) (f : epoch u+r=2^(limit j v)) :
    Offer (place u) a (depth j) r (depth (limit j v)) ∧
      First (Fresh (place u)) a r := by
  have y := full j v
  rw [←z] at y
  have k := nextRecord h y.1 y.2 f
  have e : Fresh (place u)=Record (reading u) :=
    funext fun _ => propext (TrackStation.fresh h)
  rw [e]
  refine ⟨?_,k⟩
  have p := (TrackStation.fresh h).mpr k.2.1
  obtain ⟨d,l,b⟩ := p
  have g := (TrackStation.exactEnd ..).mp l
  have : d=depth (limit j v) := g.trans (TrackRay.depthOf (by rw [f,atPower]))
  rw [this] at l b
  have m : depth j≤depth (limit j v) := by
    rcases Nat.lt_or_eq_of_le (show j≤limit j v from Nat.le_add_right _ _) with p|p
    · exact Nat.le_of_lt (TrackRay.growing p)
    rw [←p];exact Nat.le_refl _
  exact ⟨m,by have := k.1;unfold stamp;omega,l,b⟩

theorem again (r i : Nat) (g : epoch u+r=2^i) :
    First (Pass (place u) (depth i)) (r+1) (r+2^i) := by
  rw [TrackStation.reaches]
  exact sampleAt _ _ (Nat.le_refl r) (Nat.lt_add_of_pos_right (Nat.two_pow_pos i))
    (by rw [g];exact Nat.dvd_refl _)

include h in
theorem pair (z : epoch u+a=launch j v) (f : epoch u+r=2^(limit j v)) :
    let R := 2^(limit j v)
    let q := depth j
    let d := depth (limit j v)
    Replies (place u) a q U V ↔ U=stamp r d+(d-q) ∧ V=U+2*R := by
  obtain ⟨x,l⟩ := first h z f
  have p := again r _ f
  constructor
  · rintro ⟨s,e,t,w,y,b,m⟩
    obtain ⟨rfl,rfl⟩ := (winner h x l).mp w
    have := First.unique y p
    unfold stamp at *;omega
  rintro ⟨b,m⟩
  exact ⟨r,_,_,(winner h x l).mpr ⟨rfl,rfl⟩,p,b,by unfold stamp at *;omega⟩

end Rule30.TrackMesh
