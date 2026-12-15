import Rule30.CompassBellCrestGridSeriesTests

/-!
A selected station distinct from the threshold has a large
ordinary light cone identical to one that reports, even if the
actual stationary detector will be silent forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

theorem spacing (h : Nat) {i j : Nat} (e : i<j) : port h i+2^h≤port h j := by
  have z := Nat.mul_le_mul_left (1+3*2^h) e
  rw [Nat.mul_succ] at z
  unfold port
  have := Nat.two_pow_pos h
  omega

theorem apart (h : Nat) {i j : Nat} (e : i≠j) :
    port h i+2^h≤port h j ∨ port h j+2^h≤port h i := by
  rcases Nat.lt_or_gt_of_ne e with l|l
  · exact .inl (spacing h l)
  exact .inr (spacing h l)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port apart)

def station (h i : Nat) := origin (port h i)
def reference (h i : Nat) := board .gt (port h i+2^h) (port h i)
def radius (h : Nat) : Int := 170*↑(2^h:Nat)+222

variable {a : Bank} {i d : Nat}

theorem window (on : a.mask[i]?=some true) (e : i≠a.n)
    (x : Int) (l : station a.h i-radius a.h≤x) (r : x≤station a.h i+radius a.h) :
    layout a x=reference a.h i x := by
  have g := Nat.two_pow_pos a.h
  have f : x≠firstPort .gt (first a) := by
    have v := Bell.Crest.Scan.Split.Grid.Series.apart a.h e
    change x≠origin (port a.h a.n)+55
    unfold station radius origin at *;omega
  have b : x≠firstPort .gt (port a.h i+2^a.h) := by
    change x≠origin (port a.h i+2^a.h)+55
    unfold station radius origin at *;omega
  have q : x∈(sites a).map (secondPort .gt) ↔ x=secondPort .gt (port a.h i) := by
    constructor
    · intro p
      obtain ⟨_,u,rfl⟩ := List.mem_map.mp p
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
      by_cases y : v.m=i
      · rw [y]
      have w := Bell.Crest.Scan.Split.Grid.Series.apart a.h y
      change station a.h i-radius a.h≤origin (port a.h v.m)+61 at l
      change origin (port a.h v.m)+61≤station a.h i+radius a.h at r
      unfold station radius origin at l r;omega
    intro p
    rw [p];exact (visible a i).mpr (.inr on)
  rw [layout,ridge,reference,literal]
  simp only [f,b,false_or,q]

def position (h i d : Nat) := station h i-41*↑d
def instant (d : Nat) := 206+129*d

theorem passage (on : a.mask[i]?=some true) (e : i≠a.n) (p : d≤2^a.h)
    (x : Int) (l : position a.h i d≤x) (r : x≤position a.h i d+16) :
    run (layout a) (instant d) x=run (reference a.h i) (instant d) x := by
  apply light_cone
  intro j u v
  unfold instant at u v
  unfold position at l r
  exact window on e _ (by unfold radius;omega) (by unfold radius;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
