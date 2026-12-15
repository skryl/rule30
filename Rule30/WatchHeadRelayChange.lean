import Rule30.WatchHeadRelayTune

/-!
The earliest differing requested instruction produces opposite
values on its own tap at every common clock age. Later program
bits can be changed freely. No bit is edited during a run.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open HeadBeacon (status)

theorem programmed (t : Nat → Nat) (b : Nat → Bool) (n j : Nat) (a : j≤n) :
    (program t b n).take j=program t b j := by
  induction n with
  | zero => rw [show j=0 by omega];rfl
  | succ n ih =>
    by_cases e : j=n+1
    · have g : (program t b (n+1)).take (program t b (n+1)).length = program t b (n+1) := List.take_length
      rw [programLength] at g
      rw [e,g]
    rw [program,List.take_append_of_le_length (by rw [programLength];omega)]
    exact ih (by omega)

theorem sameProgram {f g : Nat → Bool} (t : Nat → Nat) (n : Nat)
    (h : ∀ i<n,f i=g i) : program t f n=program t g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [program,program,ih (fun i a => h i (by omega)),h n (by omega)]

theorem beforeIndex {m i k : Nat} (l : k<slot m i) (h : seek m k<m) :
    seek m k<i := by
  have e : slot m (seek m k)=k := by
    have g := (Odometer.first_spec (fun i => slot m i==k) m).2.2
    by_cases b : slot m (seek m k)=k
    · exact b
    have y : seek m k=m := g (by change (slot m (seek m k)==k)=false;simp [b])
    omega
  by_cases b : i<seek m k
  · have := ordered b h;omega
  by_cases f : i=seek m k
  · rw [f] at l;omega
  omega

theorem common {p q : Target} {i : Nat} (e : length p=length q) (a : i<length p)
    (h : ∀ j<i,bit p j=bit q j) :
    (track p).take (slot (length p) i)=(track q).take (slot (length p) i) := by
  rw [track,track,←e,programmed _ _ _ _ (Nat.le_of_lt (selected a).1),
    programmed _ _ _ _ (Nat.le_of_lt (selected a).1)]
  apply sameProgram
  intro k l
  rw [data,data,←e]
  split
  · rename_i g
    exact h _ (beforeIndex l g)
  rfl

theorem contraryAt {p q : Target} {i : Nat} (e : length p=length q) (a : i<length p)
    (h : ∀ j<i,bit p j=bit q j) (d : bit p i≠bit q i) (t : Nat) :
    status (track p) (slot (length p) i) t≠status (track q) (slot (length p) i) t := by
  let k := slot (length p) i
  have f : k<(track p).length := by rw [trackLength];exact (selected a).1
  have g : k<(track q).length := by rw [trackLength,←e];exact (selected a).1
  have c : (track p).take k=(track q).take k := common e a h
  apply contrary k t f g c
  intro y
  have u : (track p).take (k+1)=(track q).take (k+1) := by
    rw [List.take_succ_eq_append_getElem f,List.take_succ_eq_append_getElem g,c,y]
  have r := instruction q i (by omega)
  rw [←e] at r
  apply d
  rw [←instruction p i a,←r,←HeadBeacon.suffix (track p),←HeadBeacon.suffix (track q),u]

end Rule30.HeadRelay
