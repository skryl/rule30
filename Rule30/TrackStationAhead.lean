import Rule30.TrackStationLearn

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

def Next (B : Board) (t f d : Nat) := First (Known B t) (f+1) d

variable {u : Word} (h : u≠[]) {t j k : Nat} {b : Bool} {v : Word}

theorem margin (j : Nat) (b : Bool) (v : Word) :
    2*2^(j+1)<launch j (b::v) := by
  rw [Queue.formula,Queue.body,Nat.pow_succ,show 2*(2^j*2)=2^j*4 by omega]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

include h in
theorem next (e : epoch u+t=launch j (b::v)) :
    Next (place u) (t+2^j) (depth j) (depth (j+1)) := by
  have z := margin j b v
  refine ⟨TrackRay.growing (show j<j+1 by omega),
    (learned h).mpr ⟨_,by omega,rfl⟩,?_⟩
  intro d a y g
  obtain ⟨i,_,rfl⟩ := (learned h).mp g
  by_cases l : i≤j
  · rcases Nat.lt_or_eq_of_le l with x|x
    · have := TrackRay.growing x;omega
    subst i;omega
  rcases Nat.lt_or_eq_of_le (show j+1≤i by omega) with x|x
  · have := TrackRay.growing x;omega
  subst i;omega

include h in
/-- For every generated head the next station was absent at
installation. Its first authentic interruption arrived before launch,
even including the full physical flight of its discovering sweep. -/
theorem ahead (l : u.length≤k) (e : epoch u+t=launch (3*k) (b::v)) :
    let d := depth (3*k+1)
    ¬(place u).initial d ∧ ∃s,s+d/2<t ∧ EndAt (place u) s d ∧ Fresh (place u) s := by
  dsimp only
  have g : base u<3*k+1 := by unfold TrackNeedle.base;omega
  have y := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show base u+1≤3*k+1 by omega)
  have := (origin h).2
  let s := 2^(3*k+1)-epoch u
  have z : epoch u+s=2^(3*k+1) := Nat.add_sub_of_le (by omega)
  have := margin (3*k) b v
  have := TrackRay.near (3*k+1)
  refine ⟨?_,s,by omega,(exactEnd ..).mpr ?_,(fresh h).mpr (newRecord h z)⟩
  · rintro ⟨i,f,r⟩
    have := label r;omega
  exact (TrackRay.depthOf (by rw [z,atPower])).symm

end Rule30.TrackStation
