import Rule30.TrackPostCommon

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

def col (u : Word) (a : Nat) := edge u+↑a-2
def trace (u : Word) (a r : Nat) := run (input u) (a+r) (col u a)
def lag (j : Nat) := depth [false] (j+1)-2
def polarity (j : Nat) := ray [false] (3*2^j+lag j) j

variable {u v : Word} (h : u≠[]) (g : v≠[]) {a i j : Nat}

include h in
theorem lagSpec (j : Nat) : 0<lag j ∧ lag j+2=depth u (j+1) := by
  have z := TrackStripe.far u j
  rw [lag,←fixedDepth h (show [false]≠[] by decide)];omega

theorem increasing {i j : Nat} (w : i<j) : lag i<lag j := by
  have q := growing [false] (show i+1<j+1 by omega)
  have z := TrackStripe.far [false] i
  unfold lag;omega

theorem atCell (u : Word) (a r : Nat) : trace u a r=cell u (a+r) (r+2) := by
  unfold trace cell origin col;congr 1;omega

include h g in
theorem common (a : Nat) : trace u a=trace v a := by
  funext r;rw [atCell,atCell,same h g]

include h in
theorem atLag (a j : Nat) : trace u a (lag j)=ray u (a+lag j) j := by
  rw [trace,TrackNext.ray,TrackNext.site,←(lagSpec h j).2]
  congr 1;unfold col;omega

include h in
theorem read (j : Nat) (b : Bool) (v : Word) :
    (trace u (launch j (b::v)) (lag j) == polarity j)=b := by
  rw [atLag h,polarity,←fixedRay h (show [false]≠[] by decide),decode]

theorem shiftedTrace (u : Word) (a z r : Nat) :
    trace u (a+z) r=run (Ruler.frame (input u) z) (a+r) (col u a) := by
  rw [trace,show a+z+r=z+(a+r) by omega,run_add]
  unfold Ruler.frame;rw [shifted]
  congr 1;unfold col;omega

end Rule30.TrackPost
