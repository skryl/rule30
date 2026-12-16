import Rule30.TrackPostWrite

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

def Reuse (u : Word) (d s : Nat) :=
  0<s ∧ s%2=0 ∧ Diff u s d ∧ KnownLag u s d

def Ready (u : Word) (a d e : Nat) (b : Bool) :=
  Reuse u d a ∧ First (KnownLag u a) (d+1) e ∧
    ∃s,First (Reuse u d) 1 s ∧ (trace u a e == trace u s e)=b

def End (u : Word) (a : Nat) := ∃d,Diff u a d ∧ ¬KnownLag u a d

variable {u : Word} (h : u≠[]) {a j : Nat}

theorem inject {i j : Nat} (v : lag i=lag j) : i=j := by
  rcases Nat.lt_trichotomy i j with f|f|f
  · have := increasing f;omega
  · exact f
  have := increasing f;omega

include h in
theorem used (a j : Nat) : KnownLag u a (lag j) ↔ 2^(j+1)<a := by
  rw [lagClock h]
  constructor
  · rintro ⟨i,l,v⟩;rw [inject v];exact l
  exact fun l => ⟨_,l,rfl⟩

include h in
theorem learn (j : Nat) : First (Reuse u (lag j)) 1 (3*2^(j+1)) := by
  have z := Nat.two_pow_pos (j+1)
  have p := TrackNext.primeRank (j+1)
  refine ⟨by omega,⟨by omega,by rw [Nat.pow_succ];omega,
    label h (by omega) p,(used h _ _).mpr (by omega)⟩,?_⟩
  intro t _ l e
  obtain ⟨w,v,g,k⟩ := e
  have m := TrackNative.eligible (j:=1) w
  rw [Nat.pow_one,Nat.dvd_iff_mod_eq_zero] at m
  have r : level t=level t-1+1 := by omega
  have x := inject (First.unique g (label h w r))
  have y : level t=j+1 := by omega
  have f := (used h _ _).mp k
  rw [←y] at f
  have b := TrackNext.spent w f
  rw [y] at b;omega

include h in
theorem following (l : 2^(j+2)<a) :
    First (KnownLag u a) (lag j+1) (lag (j+1)) := by
  refine ⟨increasing (by omega),(used h ..).mpr l,?_⟩
  intro i f r g
  obtain ⟨k,_,rfl⟩ := (lagClock h).mp g
  rcases Nat.lt_trichotomy k j with z|z|z
  · have := increasing z;omega
  · subst k;omega
  rcases Nat.lt_or_eq_of_le (show j+1≤k by omega) with y|y
  · have := increasing y;omega
  subst k;omega

end Rule30.TrackPost
