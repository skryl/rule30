import Rule30.TrackNextPass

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

variable {u : Word} (h : u≠[]) {a d j : Nat}

theorem primeRank (j : Nat) : level (3*2^j)=j := by
  rw [Nat.mul_comm];exact rank (location j 1)

include h in
theorem prime (j : Nat) : Primer u (3*2^j) (depth u (j+1)) := by
  have w := Nat.two_pow_pos j
  have l := primeRank j
  refine ⟨by omega,(visited h).mpr (by rw [l];exact ⟨by omega,by omega,rfl⟩),?_⟩
  intro s p b v
  obtain ⟨f,x,y⟩ := (visited h).mp v
  have z := spent f x
  have r : j=level s := Nat.succ.inj (monotone _ y)
  rw [←r] at z;omega

include h in
theorem reach (p : Visit u a d) : delay d≤a := by
  obtain ⟨w,l,rfl⟩ := (visited h).mp p
  have v := spent w l
  have z := TrackStripe.near u (level a)
  unfold delay;omega

/-- A four-state latch, empty, occupied, or carrying a
calibrated polarity. First acquisition occurs at a first low.
The next event, from the preceding occupied position, writes the bit. -/
def Stored (u : Word) (a d : Nat) (b : Bool) :=
  ∃s,Primer u s d ∧ s≤a ∧ raw u s d=b

theorem kept {b c : Bool} (x : Stored u a d b) (y : Stored u a d c) : b=c := by
  obtain ⟨s,g,_,rfl⟩ := x
  obtain ⟨t,f,_,rfl⟩ := y
  rw [First.unique g f]

include h in
theorem learnedBit (p : Visit u a d) :
    Stored u a d (raw u (3*2^(level a)) d) := by
  obtain ⟨w,l,rfl⟩ := (visited h).mp p
  exact ⟨_,prime h _,spent w l,rfl⟩

theorem prior (x : Primer u a d) : Known u a d := by
  obtain ⟨_,⟨_,_,_,_,l⟩,_⟩ := x
  exact l.2.1

end Rule30.TrackNext
