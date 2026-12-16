import Rule30.TrackDuetSearch

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

def base (f : Film) (T : Nat) := 3*T+offset f T

def shift (f : Film) (T n : Nat) : Row :=
  fun i => f (T+offset f T+n) (i-↑(2*T:Nat))

def site (f : Film) (E T : Nat) :=
  find (f (base f T)) (shift f T 0) (E+base f T)

theorem acquire {x : Row} {D : Dates} {E T : Nat}
    (h : Schedule D) (g : Ready x (slot 0)) (l : Tail x E)
    (p : 8*blockTime≤T) (z : blockTime∣T) (w : Band D T) :
    let f := before x D
    6≤site f E T ∧ Rightmost (f (base f T)) (shift f T 0) (site f E T) := by
  let f := before x D
  let d := offset f T
  have a : mismatch f T d=true := beacon g h p z w
  have b : f (base f T) 6≠shift f T 0 6 := by
    unfold mismatch at a
    simpa [shift,base,d] using a
  refine found (by unfold base;unfold blockTime at p;omega) b ?_
  intro i v
  change ↑(E+(3*T+d):Nat)<i at v
  change before x D (3*T+d) i=before x D (T+d+0) (i-↑(2*T:Nat))
  rw [blank l _ _ _ (by omega),blank l _ _ _ (by omega)]

end Rule30.TrackDuet
