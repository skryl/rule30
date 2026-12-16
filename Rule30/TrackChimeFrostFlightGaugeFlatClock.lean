import Rule30.TrackChimeFrostFlightGaugeFlatRay

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! The ray just beyond a joint prefix is a complete clock
for that prefix. Every reset starts a longest possible streak. -/

theorem away (r : Nat) (h : 1≤r) : 3≤singleton.distance r := by
  have b : singleton.distance 1=3 := by decide +kernel
  by_cases m : r=1
  · rw [m,b];omega
  have := Sieve.strict singleton (show 1<r by omega)
  omega

theorem inside (r d : Nat) (e : d∈taps r) :
    0<d ∧ d<singleton.distance r := by
  induction r with
  | zero => simp [taps] at e
  | succ r ih =>
    have z := Sieve.strict singleton (show r<r+1 by omega)
    rw [taps,List.mem_cons] at e
    rcases e with rfl|e
    · exact ⟨positive r,z⟩
    have := ih e
    omega

theorem resets (w : Word) (r t : Nat) :
    Clear (Ribbon.row w) (Ribbon.edge w) (singleton.distance r) t ↔
    Split.Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) t := by
  constructor
  · intro h d l
    exact h d (inside r d l).1 (inside r d l).2
  rw [Split.uniform]
  rintro ⟨k,rfl⟩ p a b
  have g := singleton.periodic 0 r k (15-↑p) (by
    change (15:Int)-↑(singleton.distance r)<15-↑p;omega)
  rw [Clock.row,Clock.row,show singleton.P=1 from rfl,Nat.one_mul,Nat.one_mul,Nat.zero_add] at g
  change Ruler.frame spark (2^r*k) (15-↑p)=Ruler.frame spark 0 (15-↑p) at g
  rw [Ribbon.raw _ _ _ a,g,Ruler.origin,edgeSpark.2 _ (by omega)]

theorem reset (w : Word) (r t : Nat) (h : 1≤r) :
    Stable (Ribbon.row w) (Ribbon.edge w) (singleton.distance r) t ↔
    Split.Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) t := by
  rw [clear w _ _ (away r h),resets]

theorem dates (w : Word) (r t : Nat) (h : 1≤r) :
    Stable (Ribbon.row w) (Ribbon.edge w) (singleton.distance r) t ↔ 2^r ∣ t := by
  rw [reset _ _ _ h,Split.uniform]

theorem maximal (w : Word) (d t : Nat) (h : 0<d) :
    ¬∀u,u≤span d+1 → cell (Ribbon.row w) (Ribbon.edge w) (t+u) d=
      cell (Ribbon.row w) (Ribbon.edge w) t d := by
  rw [reference _ _ _ _ h,interval]
  intro f
  have z := f 15 (by omega) (by unfold span;omega)
  rw [anchor t _ (by omega),edgeSpark.1] at z
  contradiction

theorem duration (w : Word) (d t : Nat) (h : 0<d)
    (g : Stable (Ribbon.row w) (Ribbon.edge w) d t) :
    cell (Ribbon.row w) (Ribbon.edge w) (t+(span d+1)) d≠
      cell (Ribbon.row w) (Ribbon.edge w) t d := by
  intro f
  apply maximal w d t h
  intro u a
  by_cases b : u=span d+1
  · rw [b,f]
  exact g u (by omega)

theorem disjoint (r : Nat) (h : 1≤r) :
    span (singleton.distance r)<2^r := by
  have y := (dates [] r 0 h).mpr (Nat.dvd_zero _)
  by_cases l : 2^r≤span (singleton.distance r)
  · have v := y _ l
    rw [Nat.zero_add,((nearest ..).mpr rfl).2.1,Ribbon.raw _ _ _ (positive _),
      Ruler.origin,edgeSpark.2 _ (by have := positive r;omega)] at v
    contradiction
  omega

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
