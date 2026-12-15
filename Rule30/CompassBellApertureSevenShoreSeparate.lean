import Rule30.CompassBellApertureSevenShoreSplit
import Rule30.CompassRingColorUpper
import Rule30.CompassTriadFinite

/-!
The labels on sufficiently clocked comparison tapes defeat
every finite-state recognizer, even after arbitrary minimum
numbers of initial negative tests. Hold the entire initial
clock fixed while making the distinguishing cuts.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Rotor.Front.Pair.Compass.Triad (numbers)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular observable upper)
open Tag (Bits)

theorem separate (d : Nat) {L : Bits → Prop}
    (labels : ∀ k n m,d≤n → d≤m → extent n m≤2^k → (L (input k n m) ↔ m≤n)) :
    ¬regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  let k := extent (d+count.size) (d+count.size)
  let pos (i : Nat) := (beforeTape k (d+i)).foldl step init
  have test (i j : Nat) (u : i<count.size+1) (v : j<count.size+1) :
      flag ((afterTape (d+j)).foldl step (pos i))=true ↔ j≤i := by
    have a : extent (d+i) (d+j)≤2^k := by
      apply Nat.le_trans _ (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
      unfold k extent
      omega
    rw [show (afterTape (d+j)).foldl step (pos i)=(input k (d+i) (d+j)).foldl step init
      by rw [layout,List.foldl_append],ok,labels _ _ _ (by omega) (by omega) a]
    omega
  suffices count.size+1≤count.size by omega
  apply numbers (fun i => count.index (pos i)) _ _ (fun _ _ => count.below _)
  intro i j u v e
  have p := count.distinct _ _ e
  have a := (test i i u u).mpr (Nat.le_refl _)
  have b := (test j j v v).mpr (Nat.le_refl _)
  rw [p] at a
  rw [←p] at b
  exact Nat.le_antisymm ((test j i v u).mp a) ((test i j u v).mp b)

theorem nonregular : ¬regular reaches :=
  separate 0 (fun _ _ _ _ _ p => marked p)

theorem alwaysOn : ¬regular detects :=
  separate 0 (fun k n m _ _ _ => physical k n m)

theorem noColor : ¬observable reaches :=
  fun h => nonregular (upper h)

end Rule30.Watched.Control.Seven.Edge.Shore
