import Rule30.TrackStripeResult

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

/-- A first low at an occupied offset sends the sweep farther
west to the first strictly deeper mark. -/
def Visit (u : Word) (a d : Nat) :=
  0<a ∧ ∃e,EndAt u a e ∧ Known u a e ∧ First (Known u a) (e+1) d

def Primer (u : Word) (s d : Nat) := First (fun t => Visit u t d) 1 s

variable {u : Word} (h : u≠[]) {a j k d : Nat}

theorem monotone (u : Word) (v : depth u j=depth u k) : j=k := by
  rcases Nat.lt_trichotomy j k with g|g|g
  · have := growing u g;omega
  · exact g
  have := growing u g;omega

theorem spent (w : 0<a) (l : 2^(level a)<a) : 3*2^(level a)≤a := by
  obtain ⟨m,y⟩ := odd a w
  have z : 3≤2*m+1 := by
    cases m with
    | zero => simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at y;omega
    | succ m => omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (Nat.le_of_eq y.symm)

include h in
theorem next (w : 0<a) (l : 2^(level a)<a) :
    First (Known u a) (depth u (level a)+1) (depth u (level a+1)) := by
  have v := spent w l
  refine ⟨growing u (by omega),(learned h).mpr ⟨_,by rw [Nat.pow_succ];omega,rfl⟩,?_⟩
  intro i p y g
  obtain ⟨k,_,rfl⟩ := (learned h).mp g
  rcases Nat.lt_trichotomy k (level a) with z|z|z
  · have := growing u z;omega
  · subst k;omega
  rcases Nat.lt_or_eq_of_le (show level a+1≤k by omega) with x|x
  · have := growing u x;omega
  subst k;omega

include h in
theorem visited : Visit u a d ↔ 0<a ∧ 2^(level a)<a ∧ d=depth u (level a+1) := by
  constructor
  · rintro ⟨w,i,f,x,y⟩
    have := f.unique (scan h a w);subst i
    obtain ⟨j,l,r⟩ := (learned h).mp x
    have := monotone u r;subst j
    exact ⟨w,l,y.unique (next h w l)⟩
  rintro ⟨w,l,rfl⟩
  exact ⟨w,_,scan h a w,(learned h).mpr ⟨_,l,rfl⟩,next h w l⟩

end Rule30.TrackNext
