import Rule30.TrackStationChoose

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

variable {u : Word} (h : u≠[]) {t j : Nat} {b : Bool} {v : Word}

theorem arrival (e : epoch u+t=launch j (b::v)) :
    Pass (place u) (depth (j+1)) (t+2^j) := by
  have x := (TrackRay.hits e).1
  have y := TrackRay.growing (show j+1<j+3 by omega)
  intro i p
  have d := (terminal u (t+2^(j))).2.2 i (Nat.zero_le _)
    (by rw [x];split <;> omega)
  cases r : bit (place u) (t+2^(j)) i <;> simp_all

include h in
theorem selected (e : epoch u+t=launch j (b::v)) :
    let d := if b then t+2^j else t+3*2^j
    Choose (place u) t (depth j) (t+2^j) b d (depth (j+3)) ∧
      epoch u+d=launch (j+3) v := by
  have g := Queue.aligned j (b::v)
  rw [←e] at g
  have z := Nat.two_pow_pos j
  obtain ⟨l,_,_,_⟩ := times u j (Nat.le_refl t) (by omega) g
  have y := (TrackRay.dual e).1.1
  have q := (measured e).2.2
  rw [choice,(measured e).1] at q
  refine ⟨⟨?_,⟨depth (j+1),next h e,arrival e,?_,?_⟩,?_⟩,q⟩
  · rw [reaches];exact l
  · rw [bit,east];exact y.symm
  · rw [reaches];cases b
    · have a := arrival e
      rw [reaches] at a
      have l := (low u (j+1) _).mp a
      have f := sampleAt u (j+1) (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) l
      rw [show t+2^j+2^(j+1)=t+3*2^j by rw [Nat.pow_succ];omega] at f
      exact f
    exact rfl
  apply (exactEnd ..).mpr
  exact (TrackRay.depthOf (by rw [q,indexed])).symm

include h in
/-- All generated heads use a naturally discovered station. The first
hit is already decisive before any further arrivals are processed. -/
theorem generated {k : Nat} (l : u.length≤k) (e : epoch u+t=launch (3*k) (b::v)) :
    let B := place u
    let a := t+2^(3*k)
    ∃d,¬B.initial d ∧ (∃s,s+d/2<t ∧ EndAt B s d ∧ Fresh B s) ∧
      Next B a (depth (3*k)) d ∧ Pass B d a ∧ bit B a d=b ∧ a+d/2≤t+3*2^(3*k) := by
  have g := ahead h l e
  have z := TrackRay.near (3*k+1)
  rw [Nat.pow_succ] at z
  refine ⟨_,g.1,g.2,next h e,?_,?_,by omega⟩
  · exact arrival e
  rw [bit,east]
  exact (TrackRay.dual e).1.1

end Rule30.TrackStation
