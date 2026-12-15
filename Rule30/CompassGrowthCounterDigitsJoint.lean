import Rule30.CompassGrowthCounterDigitsCrossing

/-!
Place the explicit dyadic taps on the same growing trajectory.
No gap in the high digit indices is needed. A chosen tap's release
persists at every later sample and preserves the lower digits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
open Stop (detector)
open Ruler (frame)

variable (x y : Nat) (b : Bool)

def base := Joint.number x y-1
def high := (23:Int)+106*↑(count x y)
def origin := run (code.row (input x y b)) (count x y+10)
def digit := ray (origin x y b) (base x y+1) (high x y)

theorem positive : 0<count x y := by
  rw [count,script,List.length_append,boot_length]
  omega

theorem position : base x y+1=Joint.number x y := by
  have f := positive x y
  unfold count at f
  unfold base Joint.number station;omega

theorem edge : Beacon.edge (base x y+1)=8+104*↑(count x y) := by
  rw [position]
  unfold Beacon.edge Queue.Flare.gate Joint.number station count
  omega

theorem installed (a : answer x y b=true) :
    Source (origin x y b) (base x y+1) (high x y) := by
  rw [origin,prepared,run_add,position]
  let p := (13:Int)+105*↑(count x y)
  have f : ∀ j>p,row x y b j=false := by
    intro j h
    rw [row,seed,(geometry _).1,if_neg (by unfold p count at h;omega),
      if_neg (by unfold p count at h;omega)]
  have d : high x y=p+↑(count x y)+10 := by unfold high p;omega
  rw [d]
  apply source (Joint.armed x y b a) _ (blank f _)
  rw [←position,edge]
  unfold p
  have : (0:Int)≤↑(count x y) := Int.ofNat_nonneg _
  omega

theorem capacity (a : answer x y b=true) (i t k : Nat) (w : Arithmetic.Tape) :
    let p := Transit.Front.find (origin x y b) 143 (digit x y b) i t w k
    p<2^k ∧ Arithmetic.Agree k
      (Transit.Front.sample (origin x y b) 143 (digit x y b) i t p) w :=
  (installed x y b a).rays.finds i t k w

theorem release (a : answer x y b=true) (k m : Nat) (l : m+28+2*count x y≤k) :
    let z := origin x y b
    let r := digit x y b
    let n := base x y
    let d := crossing n (r k)
    let u := alter z n (r k)
    m≤d ∧ ¬detector.eventually z ∧ detector.fires (run u (delay n (r k))) ∧
      (∀ t<delay n (r k), ¬detector.fires (run u t)) ∧
      ∀ t, frame u t (r k+↑d)= !(frame z (d+t) (r k)) ∧
        ∀ i<k, frame u t (r i+↑d)=frame z (d+t) (r i) := by
  have g := installed x y b a
  let j := digit x y b k
  have e : j+13+↑m≤Beacon.edge (base x y+1) := by
    have u : j≤high x y-↑k := (g.range k).2
    rw [edge];unfold high at u;omega
  obtain ⟨f,q⟩ := g.trigger (j:=j) (by omega)
  refine ⟨?_,g.quiet,f,q,fun t => ?_⟩
  · change m≤crossing (base x y) j
    have u := (alignment (slot (base x y) j)).2.1
    have r : 13+m≤gap (base x y) j := by unfold gap;omega
    unfold crossing;omega
  have r := preserved (origin x y b) (base x y) j t
  exact ⟨r.1,fun i h => r.2 _ (g.rays.earlier h)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
