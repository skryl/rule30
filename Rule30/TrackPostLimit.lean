import Rule30.TrackPostGate

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

/-- A lag is remembered after it first distinguished a post from
the reference. Only strictly earlier positive even ages count. -/
def KnownLag (u : Word) (c d : Nat) :=
  ∃s,0<s ∧ s%2=0 ∧ s<c ∧ Diff u s d

def Tall (u : Word) (c d : Nat) :=
  KnownLag u c d ∧ ∀e,KnownLag u c e → e≤d

variable {u : Word} (h : u≠[]) {c d e j : Nat}

theorem Tall.unique (x : Tall u c d) (y : Tall u c e) : d=e :=
  Nat.le_antisymm (y.2 _ x.1) (x.2 _ y.1)

include h in
theorem lagClock : KnownLag u c d ↔ ∃j,2^(j+1)<c ∧ d=lag j := by
  constructor
  · rintro ⟨s,w,x,y,v⟩
    have g := TrackNative.eligible (j:=1) w
    rw [Nat.pow_one,Nat.dvd_iff_mod_eq_zero] at g
    let j := level s-1
    have l : level s=j+1 := by unfold j;omega
    have z := boundAge w
    rw [l] at z
    exact ⟨j,by omega,First.unique v (label h w l)⟩
  rintro ⟨j,l,rfl⟩
  have w := Nat.two_pow_pos (j+1)
  exact ⟨_,w,by rw [Nat.pow_succ];omega,l,label h w (levelAt _)⟩

include h in
theorem tallest (w : 2^(j+2)<2*c) (b : c≤2^(j+2)) : Tall u c (lag j) := by
  have q : 2^(j+1)<c := by rw [Nat.pow_succ] at w;omega
  refine ⟨(lagClock h).mpr ⟨_,q,rfl⟩,?_⟩
  intro e p
  obtain ⟨i,v,rfl⟩ := (lagClock h).mp p
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact Nat.le_of_lt (increasing l)
  · subst i;omega
  have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show j+2≤i+1 by omega)
  omega

include h in
theorem bound (j : Nat) (v : Word) :
    Tall u (launch (j+3) v) (lag (limit (j+3) v-2)) := by
  have r := TrackNeedle.full (j+3) v
  apply tallest h <;>
    rw [show limit (j+3) v-2+2=limit (j+3) v by unfold Queue.limit;omega] <;>
    omega

end Rule30.TrackPost
