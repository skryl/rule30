import Rule30.TrackStationSetup

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

theorem label {i j : Nat} (e : depth i=depth j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := TrackRay.growing l;omega
  · exact l
  have := TrackRay.growing l;omega

variable {u : Word} (h : u≠[]) {t d : Nat}

theorem cost (u : Word) (t : Nat) : 2^(level (epoch u+t))≤epoch u+t := by
  obtain ⟨m,v⟩ := odd _ (TrackRay.age u t)
  have g := Nat.mul_le_mul_left (2^(level (epoch u+t))) (show 1≤2*m+1 by omega)
  rw [Nat.mul_one] at g;omega

include h in
theorem learned :
    Known (place u) t d ↔ ∃i,2^i<epoch u+t ∧ d=depth i := by
  obtain ⟨a,b⟩ := origin h
  constructor
  · rintro (⟨i,g,f⟩|⟨s,l,e⟩)
    · have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) g
      exact ⟨i,by omega,f⟩
    have := cost u s
    exact ⟨_,by omega,(exactEnd u s d).mp e⟩
  rintro ⟨i,v,rfl⟩
  by_cases l : i≤base u
  · exact .inl ⟨i,l,rfl⟩
  have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show base u+1≤i by omega)
  have e : epoch u+(2^i-epoch u)=2^i := Nat.add_sub_of_le (by omega)
  refine .inr ⟨2^i-epoch u,by omega,(exactEnd ..).mpr ?_⟩
  exact (TrackRay.depthOf (by rw [e,atPower])).symm

include h in
theorem fresh : Fresh (place u) t ↔ Record (reading u) t := by
  rw [exactRecord h]
  constructor
  · rintro ⟨d,e,l⟩
    have := cost u t
    refine ⟨level (epoch u+t),?_⟩
    exact Nat.le_antisymm (Nat.le_of_not_lt fun a =>
      l ((learned h).mpr ⟨_,a,(exactEnd ..).mp e⟩)) this
  rintro ⟨i,e⟩
  have a := TrackRay.depthOf (u:=u) (t:=t) (k:=i) (by rw [e,atPower])
  refine ⟨_,terminal u t,?_⟩
  intro y
  obtain ⟨j,z,w⟩ := (learned h).mp y
  have := label (a.symm.trans w)
  subst j;omega

end Rule30.TrackStation
