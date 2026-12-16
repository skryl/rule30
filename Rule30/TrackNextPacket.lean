import Rule30.TrackNextDecode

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

/-- Fresh interruptions terminate immediately. An occupied
interruption continues to the next mark. -/
def Send (u : Word) (a T : Nat) (x : Message) :=
  ∃d, T=a+delay d+((TrackStripe.origin u a-↑(delay d))-edge u).toNat ∧
  ((EndAt u a d ∧ ¬Known u a d ∧ x.fresh=true ∧ x.high=false) ∨
   (Visit u a d ∧ x.fresh=false ∧ ∃b,Stored u a d b ∧ x.high=(raw u a d == b)))

def packet (u : Word) (a : Nat) : Message :=
  if a=2^(level a) then ⟨false,true⟩ else ⟨read u a (level a),false⟩

def Channel (u : Word) (p : Wire) := ∀a,0<a → Send u a (2*a) (p a)

variable {u : Word} (h : u≠[]) {a T : Nat} {x : Message}

include h in
theorem new (w : 0<a) :
    ¬Known u a (depth u (level a)) ↔ a=2^(level a) := by
  rw [TrackStripe.fresh h w]
  constructor
  · rintro ⟨i,rfl⟩;rw [levelAt]
  exact fun g => ⟨_,g⟩

include h in
theorem receipt (w : 0<a) : Send u a T x ↔ T=2*a ∧ x=packet u a := by
  have f := scan h a w
  have r := (TrackStripe.distance u a _ (TrackStripe.cutoff u a w)).2
  constructor
  · rintro ⟨d,y,(⟨e,p,g,b⟩|⟨v,g,c,k,z⟩)⟩
    · have := e.unique f;subst d
      rw [packet,if_pos ((new h w).mp p)]
      exact ⟨y.trans r,by cases x;simp_all⟩
    have q := learnedBit h v
    obtain ⟨_,l,j⟩ := (visited h).mp v
    have m := (TrackStripe.distance u a d (reach h v)).2
    rw [packet,if_neg (by omega),read]
    rw [kept k q,j] at z
    exact ⟨y.trans m,by cases x;simp_all⟩
  rintro ⟨rfl,rfl⟩
  rw [packet]
  split
  · rename_i g
    exact ⟨_,r.symm,.inl ⟨f,(new h w).mpr g,rfl,rfl⟩⟩
  rename_i g
  have l := boundAge w
  have v : Visit u a (depth u (level a+1)) := (visited h).mpr ⟨w,by omega,rfl⟩
  exact ⟨_,(TrackStripe.distance u a _ (reach h v)).2.symm,
    .inr ⟨v,rfl,_,learnedBit h v,rfl⟩⟩

end Rule30.TrackNext
