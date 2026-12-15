import Rule30.ForwardLoomBlinkMount

/-! Preserve entire three-cell readings at each earlier legal
launch, even after a length-selected dilation of the clock. -/
namespace Rule30.ForwardLoom.Blink
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Glass (slot)
open Lens (stretch factor)
open Ruler (frame)

theorem aligned (a : Clock) (m i e : Nat) : Window (age (stretch a m 0) e) a i := by
  intro x b v g d l r
  have u := initial (stretch a m 0) i e x b v g d l r
  rw [u,Lens.slot,Lens.row,Lens.extra]
  exact a.periodic _ _ _ _ (by have := Glass.span a i;omega)

namespace Mount
variable (q : Mount) (m e : Nat)

def clock := stretch (q.mounted (factor m*e)) m e

theorem wrapper : (q.clock m e).x=q.physical (factor m*e) := rfl
theorem rateAt : (q.clock m e).P=q.ref.P*factor m := rfl
theorem unwrapped : (q.clock m e).x=start q.t (q.source (factor m*e)) := rfl

theorem saved (k : Nat) : (q.clock m e).table k (q.clock m e).x=q.ref.table k q.ref.x :=
  (Lens.table (q.mounted _) m e k).trans (q.table _ k)

theorem traced (n : Nat) (i : Int) (l : ray q.t≤i) :
    (q.clock m e).row n i=(stretch q.ref m 0).row (e+n) (i+q.shift) := by
  rw [clock,Lens.row,Lens.row,Nat.mul_add,Clock.add]
  exact q.trace _ _ _ l

theorem notch (k : Nat) (l : k≤q.address+1) :
    (q.clock m e).tap k=q.ref.tap k-q.shift := by
  rw [clock,Lens.tap]
  have d : ray q.t≤q.ref.tap k-q.shift := by
    unfold shift
    rcases Nat.lt_or_eq_of_le l with z|z
    · have := q.ref.decreasing z
      omega
    rw [z];omega
  apply Rightmost.unique ((q.mounted (factor m*e)).change k)
  have a := (age q.ref (factor m*e)).change k
  rw [location] at a
  change Rightmost (frame (q.physical (factor m*e)) (q.ref.P*2^k)) (q.physical (factor m*e)) _
  constructor
  · rw [q.trace _ _ _ d,q.initial _ _ d,Int.sub_add_cancel]
    exact a.1
  intro j h
  rw [q.trace _ _ _ (by omega),q.initial _ _ (by omega)]
  exact a.2 _ (by omega)

theorem point : (q.clock m e).tap (q.address+1)+↑q.t=site q.t := by
  rw [q.notch _ _ _ (by omega),shift,ray];omega

theorem light {i : Nat} (l : 3*i+4≤q.address+1) : Window (q.clock m e) q.ref i := by
  apply (aligned q.ref m i e).transport (u:=q.clock m e) rfl
  intro n d _ h
  have g : ray q.t≤slot q.ref i-q.shift-d := by
    have b : q.ref.tap (q.address+1)≤q.ref.tap (3*i+4) := by
      rcases Nat.lt_or_eq_of_le l with v|v
      · exact Int.le_of_lt (q.ref.decreasing v)
      rw [v];omega
    have := Glass.span q.ref i
    unfold shift
    omega
  have t : slot (q.clock m e) i=slot q.ref i-q.shift :=
    q.notch _ _ _ (by omega)
  rw [t,aged,show slot (age (stretch q.ref m 0) e) i=slot q.ref i from
      (location ..).trans (Lens.slot ..),q.traced _ _ _ _ g]
  congr 1
  omega

end Mount
end Rule30.ForwardLoom.Blink
