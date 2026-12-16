import Rule30.TrackNeedleFlight

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

/-- Starting strictly after s, wait for the first and third observations
at least as far west as the stored front position. -/
def Scan (p : Nat → Int) (s : Nat) (front : Int) (a c : Nat) :=
  let low := fun i => p i≤front
  First low (s+1) a ∧ ∃b,First low (a+1) b ∧ First low (b+1) c

def front (u : Word) (j : Nat) := TrackBeacon.clock.tap j-anchor u

theorem Scan.unique {p : Nat → Int} {s a b c d : Nat} {f : Int}
    (x : Scan p s f a c) (y : Scan p s f b d) : a=b ∧ c=d := by
  obtain ⟨r,_,m,n⟩ := x
  obtain ⟨e,_,g,l⟩ := y
  have z := r.unique e
  subst b
  have := m.unique g
  subst_vars
  exact ⟨rfl,n.unique l⟩

variable (u : Word) (j : Nat) {s t : Nat}

theorem low (b : Nat) : reading u b≤front u j ↔ 2^j∣epoch u+b := by
  have e : 0<epoch u+b := Nat.lt_of_lt_of_le (Queue.range 0 u).1 (Nat.le_add_right _ _)
  rw [reading,front,←below _ _ e]
  omega

theorem sampleAt (l : t≤s) (r : s<t+2^j) (h : 2^j∣epoch u+t) :
    First (fun i => reading u i≤front u j) (s+1) (t+2^j) := by
  refine ⟨by omega,(low _ _ _).mpr ?_,?_⟩
  · rw [←Nat.add_assoc]
    exact Nat.dvd_add h (Nat.dvd_refl _)
  intro i p v q
  have a := (low _ _ _).mp q
  have b : 2^j∣i-t := by
    rw [show i-t=(epoch u+i)-(epoch u+t) by omega]
    exact Nat.dvd_sub a h
  have := Nat.le_of_dvd (by omega : 0<i-t) b
  omega

theorem times (l : t≤s) (r : s<t+2^j) (h : 2^j∣epoch u+t) :
    Scan (reading u) s (front u j) (t+2^j) (t+3*2^j) := by
  have z := Nat.two_pow_pos j
  have b : 2^j∣epoch u+(t+2^j) := by
    rw [←Nat.add_assoc];exact Nat.dvd_add h (Nat.dvd_refl _)
  have c : 2^j∣epoch u+(t+2^j+2^j) := by
    rw [←Nat.add_assoc];exact Nat.dvd_add b (Nat.dvd_refl _)
  rw [show t+3*2^j=t+2^j+2^j+2^j by omega]
  exact ⟨sampleAt _ _ l r h,_,sampleAt _ _ (Nat.le_refl _) (by omega) b,
    sampleAt _ _ (Nat.le_refl _) (by omega) c⟩

end Rule30.TrackNeedle
