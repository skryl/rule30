import Rule30.TrackPostRead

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

def Match (u : Word) (a t j : Nat) :=
  t%2=a%2 ∧ ∀r, r≤lag j → trace u t r=trace u a r

variable {u : Word} (h : u≠[]) {a t j : Nat}

include h in
theorem matchIff (w : a<t) : Match u a t j ↔ 2^(j+2)∣t-a := by
  have f := TrackNative.eligible (j:=j+2) (a:=t-a) (by omega)
  have g := TrackNative.eligible (j:=1) (a:=t-a) (by omega)
  rw [Nat.pow_one,Nat.dvd_iff_mod_eq_zero] at g
  rw [f]
  by_cases q : t%2=a%2
  · obtain ⟨m,z⟩ : ∃m,level (t-a)=m+1 := ⟨level (t-a)-1,by omega⟩
    have e := disagreement h h a (by omega) z
    rw [show a+(t-a)=t by omega] at e
    constructor
    · intro p
      rcases Nat.lt_trichotomy m j with y|y|y
      · exact False.elim (e.2.1 (p.2 _ (Nat.le_of_lt (increasing y))))
      · subst m;exact False.elim (e.2.1 (p.2 _ (Nat.le_refl _)))
      omega
    intro p
    refine ⟨q,?_⟩
    intro r l
    have k := increasing (show j<m by omega)
    exact Classical.byContradiction (e.2.2 _ (Nat.zero_le _) (by omega))
  exact iff_of_false (fun p => q p.1) (by omega)

include h in
theorem originIff (w : 0<t) : Match u 0 t j ↔ 2^(j+2)∣t := by
  rw [matchIff h w,Nat.sub_zero]

/- The current pop ends at the first later zero-prefix match.
No preferred place between the two candidate distances is excluded. -/
include h in
theorem pop (j : Nat) (b : Bool) (v : Word) :
    First (fun t => Match u 0 t j) (launch j (b::v)+1) (launch (j+3) v) := by
  have w := (Queue.range (j+3) v).1
  have p := Queue.aligned (j+3) v
  have f : 2^(j+2)∣launch (j+3) v := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) p
  have e : launch j (b::v)<launch (j+3) v ∧
      launch (j+3) v<launch j (b::v)+2^(j+2) := by
    rw [Nat.pow_add 2 j 2,show (2:Nat)^2=4 by decide]
    have := Nat.two_pow_pos j
    cases b
    · rw [←long];omega
    rw [←TrackNeedle.short];omega
  refine ⟨by omega,(originIff h w).mpr f,?_⟩
  intro t l y z
  have q := Nat.le_of_dvd (show 0<launch (j+3) v-t by omega)
    (Nat.dvd_sub f ((originIff h (by omega)).mp z))
  omega

end Rule30.TrackPost
