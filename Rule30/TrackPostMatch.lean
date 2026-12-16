import Rule30.TrackPostTrace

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

variable {u v : Word} (h : u≠[]) (g : v≠[]) {a z j : Nat}

include h g in
theorem disagreement (a : Nat) (w : 0<z) (e : level z=j+1) :
    First (fun r => trace u (a+z) r≠trace v a r) 0 (lag j) := by
  rw [←common h g]
  have x := TrackStripe.mark u w e
  have b := (lagSpec h j).2
  refine ⟨Nat.zero_le _,?_,?_⟩
  · change trace u (a+z) (lag j)≠trace u a (lag j)
    rw [shiftedTrace,trace,
      show col u a=edge u-↑(depth u (j+1))+↑(a+lag j:Nat) by unfold col;omega]
    exact (x.after _).1
  intro r _ p v
  rw [shiftedTrace,trace] at v
  exact v ((x.after (a+r)).2 _ (by unfold col;omega))

def Diff (u : Word) (a t : Nat) :=
  First (fun r => trace u a r≠trace u 0 r) 0 t

include h in
theorem label (w : 0<a) (e : level a=j+1) : Diff u a (lag j) := by
  simpa only [Nat.zero_add] using disagreement h h 0 w e

/- Beyond the first differing bit, the next marked lag already
exposes the current head. Both observations are strictly ordered. -/
include h in
theorem test (j : Nat) (b : Bool) (v : Word) :
    let A := launch (j+1) (b::v)
    Diff u A (lag j) ∧ lag j<lag (j+1) ∧
      (trace u A (lag (j+1)) == polarity (j+1))=b := by
  exact ⟨label h (Queue.range ..).1 (rank (indexed ..)),increasing (by omega),read h ..⟩

end Rule30.TrackPost
