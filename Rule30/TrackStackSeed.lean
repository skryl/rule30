import Rule30.TrackNextResult

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

def Allocate (u : Word) (i : Nat) :=
  ∃a,0<a ∧ a<epoch u ∧ 8^i∣a

theorem octal (n : Nat) : (8:Nat)^n=2^(3*n) := by
  rw [Nat.pow_mul]

theorem lower (u : Word) (n : Nat) (g : n<u.length) : 8^n≤body u := by
  have y := TrackNeedle.weight u
  have d := Nat.pow_le_pow_right (by decide : 0<(8:Nat)) (show n+1≤u.length by omega)
  rw [Nat.pow_succ,octal u.length] at d
  omega

theorem allocated (u : Word) (i : Nat) : Allocate u i ↔ i<u.length := by
  constructor
  · rintro ⟨a,w,l,d⟩
    have x := Nat.le_of_dvd w d
    by_cases v : i<u.length
    · exact v
    have p := Nat.pow_le_pow_right (by decide : 0<(8:Nat)) (show u.length≤i by omega)
    have q := (Queue.range 0 u).2
    rw [Queue.limit,Nat.zero_add,←octal] at q
    unfold epoch at l;omega
  intro w
  exact ⟨8^i,by rw [octal];exact Nat.two_pow_pos _,
    by rw [TrackStripe.formula];have := lower u i w;omega,Nat.dvd_refl _⟩

theorem seedPass (i a : Nat) :
    8^(i+1)∣a ↔ ∃k,a=8^i*(8*k) := by
  rw [Nat.pow_succ]
  exact ⟨by rintro ⟨k,rfl⟩;exact ⟨k,Nat.mul_assoc _ _ _⟩,
    by rintro ⟨k,rfl⟩;exact ⟨k,(Nat.mul_assoc _ _ _).symm⟩⟩

theorem before (u : Word) (a i : Nat) (w : a<epoch u) : 2*a+i<2*epoch u+i := by omega

end Rule30.TrackStack
