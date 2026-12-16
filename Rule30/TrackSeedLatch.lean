import Rule30.TrackSeedFold

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def Known (u : Word) (t d : Nat) := ∃s,0<s ∧ s<t ∧ EndAt u s d

variable {u : Word} {t d : Nat}

theorem levelAt (i : Nat) : level (2^i)=i := by
  have y := atPower i
  rw [index] at y
  rcases Nat.lt_trichotomy (level (2^i)) i with x|x|x
  · have := TrackBeacon.clock.decreasing x;omega
  · exact x
  have := TrackBeacon.clock.decreasing x;omega

theorem boundAge (l : 0<t) : 2^(level t)≤t := by
  obtain ⟨m,w⟩ := odd _ l
  have z := Nat.mul_le_mul_left (2^(level t)) (show 1≤2*m+1 by omega)
  rw [Nat.mul_one] at z;omega

theorem learned : Known u t d ↔ ∃i,2^i<t ∧ d=depth u i := by
  constructor
  · rintro ⟨s,l,f,x⟩
    exact ⟨_,Nat.lt_of_le_of_lt (boundAge l) f,First.unique x (exact u s l)⟩
  rintro ⟨i,b,rfl⟩
  have g := exact u (2^i) (Nat.two_pow_pos _)
  rw [levelAt] at g
  exact ⟨_,Nat.two_pow_pos _,b,g⟩

theorem latch (l : 0<t) :
    Known u (t+1) d ↔ Known u t d ∨ EndAt u t d := by
  constructor
  · rintro ⟨s,p,f,x⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ f) with y|y
    · exact .inl ⟨s,p,y,x⟩
    subst s;exact .inr x
  rintro (⟨s,p,f,x⟩|x)
  · exact ⟨s,p,by omega,x⟩
  exact ⟨t,l,by omega,x⟩

theorem first : ¬Known u 1 d := by
  rintro ⟨s,p,f,_⟩;omega

theorem fresh (l : 0<t) :
    ¬Known u t (depth u (level t)) ↔ ∃i,t=2^i := by
  constructor
  · intro z
    exact ⟨level t,Nat.le_antisymm (Nat.le_of_not_lt fun w =>
      z (learned.mpr ⟨_,w,rfl⟩)) (boundAge l)⟩
  rintro ⟨i,rfl⟩ x
  rw [levelAt] at x
  obtain ⟨j,p,y⟩ := learned.mp x
  rcases Nat.lt_or_ge j i with e|e
  · have := growing u e;omega
  have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) e;omega

end Rule30.TrackSeed
