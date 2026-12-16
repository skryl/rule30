import Rule30.TrackNextPacket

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

def code (u : Word) (t : Nat) := packet u (epoch u+t)

variable {u : Word} (h : u≠[]) {p : Wire}

include h in
theorem existsChannel : ∃p,Channel u p :=
  ⟨packet u,fun _ w => (receipt h w).mpr ⟨rfl,rfl⟩⟩

include h in
theorem view (g : Channel u p) : (fun t => p (epoch u+t))=code u := by
  funext t
  have v := TrackRay.age u t
  exact ((receipt h v).mp (g _ v)).2

include h in
theorem pulse {t : Nat} : (code u t).fresh=true ↔ Record (reading u) t := by
  rw [exactRecord h,←TrackStripe.fresh h (TrackRay.age u t),new h (TrackRay.age u t)]
  rw [code,packet]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by simp) (by assumption)

theorem decision {t j : Nat} {v : Word} {b : Bool} (e : epoch u+t=launch j (b::v)) :
    (code u t).high=b := by
  have y := delta j b v
  have z := Nat.two_pow_pos j
  rw [code,e,packet,rank (indexed ..),if_neg (by omega)]
  exact head u j b v

include h in
theorem sameFresh (t : Nat) : (code u t).fresh=(TrackCable.code u t).fresh :=
  Bool.eq_iff_iff.mpr ((pulse h).trans (TrackCable.pulse h).symm)

end Rule30.TrackNext
