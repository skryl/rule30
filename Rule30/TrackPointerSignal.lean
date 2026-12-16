import Rule30.TrackNeedleResult

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

/-- Elapsed times below describe trajectories, not stored time registers.
The two slow particles need only one bit and one trit of phase. -/
def half (t : Nat) := (t+1)/2
def third (t : Nat) := t/3

theorem oneStep (t : Nat) :
    half (t+1)=half t+(if t%2=0 then 1 else 0) ∧
    third (t+1)=third t+(if t%3=2 then 1 else 0) := by
  unfold half third
  constructor <;> split <;> omega

/-- The particle at half speed starts at r. Its unit-speed pursuer
starts at s. Their first conjunction creates a stationary mirror. -/
def Meet (r s t x : Nat) :=
  First (fun i => half (i-r)=i-s) s t ∧ x=t-s

variable {r s t x c d n : Nat}

theorem junction (l : r<s) : Meet r s (s+(s-r)) (s-r) := by
  refine ⟨⟨by omega,?_,?_⟩,by omega⟩
  · unfold half;omega
  intro i e a
  unfold half;omega

theorem Meet.unique (a : Meet r s t x) (b : Meet r s c d) : t=c ∧ x=d := by
  have := a.1.unique b.1
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  omega

/-- A particle sent on the decision tick c visits the mirror.
The reply travels west at unit speed. A nonexistent mirror cannot reply. -/
def Visit (c t x n : Nat) :=
  ∃k,First (fun i => third (i-c)=x) c k ∧ t≤k ∧ n=k+x

theorem visit (l : t≤c+3*x) : Visit c t x (c+4*x) := by
  refine ⟨c+3*x,⟨by omega,?_,?_⟩,l,by omega⟩
  · unfold third;omega
  intro i e a;unfold third;omega

theorem Visit.unique (a : Visit c t x n) (b : Visit c t x d) : n=d := by
  obtain ⟨k,z,_,e⟩ := a
  obtain ⟨j,y,_,f⟩ := b
  have := z.unique y
  omega

end Rule30.TrackPointer
