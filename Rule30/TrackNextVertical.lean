import Rule30.TrackNextSignal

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

def offset (u : Word) (j : Nat) :=
  delay (depth u j)+(depth u (j+1)-depth u j)

def column (u : Word) (a j : Nat) :=
  TrackStripe.origin u a-↑(depth u j)+↑(delay (depth u j))

theorem firstLow {u : Word} (h : u≠[]) {a j : Nat} (w : 0<a)
    (r : level a=j) :
    run (input u) (a+delay (depth u j)) (column u a j)=false := by
  have e := scan h a w;rw [r] at e
  exact e.2.1

theorem later (u : Word) (a j : Nat) :
    site u (a+offset u j) j=column u a j := by
  have v := growing u (show j<j+1 by omega)
  unfold site column TrackStripe.origin offset;omega

theorem delayed (u : Word) (j : Nat) :
    delay (depth u j)<offset u j ∧
    delay (depth u (j+1))≤offset u j ∧ offset u j≤4*2^j := by
  have v := growing u (show j<j+1 by omega)
  have y := TrackStripe.near u j
  unfold offset delay;omega

/-- On both the primer and the live launch, sample the very same
column as that sweep's interruption, a positive number of ticks later.
The first comparison bit calibrates the second. -/
theorem vertical {u : Word} (h : u≠[]) (j : Nat) (b : Bool) (v : Word) :
    let x := input u
    let a := launch j (b::v)
    let s := 3*2^j
    let p := column u a j
    let q := column u s j
    run x (a+delay (depth u j)) p=false ∧
    run x (s+delay (depth u j)) q=false ∧
    (run x (a+offset u j) p == run x (s+offset u j) q)=b := by
  have y := Nat.two_pow_pos j
  refine ⟨firstLow h (Queue.range ..).1 (rank (indexed ..)),
    firstLow h (by omega) (primeRank j),?_⟩
  dsimp only
  have g := decode u j (offset u j) b v
  rw [ray,ray,later,later] at g;exact g

end Rule30.TrackNext
