import Rule30.CopperDartGap

/-! Preserve any given dyadic head ray and calculate the next ray on a blank
western interval. Setting the bit there leaves both locations intact. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

structure Ray where
  x : Row
  period : Nat
  flip : Rightmost (frame x period) x 0

variable (c : Ray) (a : Bool)
def lane : Row := fun i => if 0<i then c.x i else if i=0 then a else false
def distance := floorGap (lane c a) 0 c.period

theorem firstRay : Rightmost (frame (lane c a) c.period) (lane c a) 0 :=
  GuardMeet.transfer c.flip (fun i l => by rw [lane,if_pos l])

theorem nextRay :
    let g := distance c a
    0<g ∧ g≤4*c.period ∧
    Rightmost (frame (lane c a) (c.period+c.period)) (lane c a) (0-↑g) :=
  gap (firstRay c a) (fun i l => by rw [lane,if_neg (by omega),if_neg (by omega)])

theorem range : 0<distance c a ∧ distance c a≤4*c.period :=
  ⟨(nextRay c a).1,(nextRay c a).2.1⟩

theorem bothRays {y : Row}
    (s : ∀i>(0:Int)-↑(distance c a),y i=lane c a i) :
    Rightmost (frame y c.period) y 0 ∧
    Rightmost (frame y (c.period+c.period)) y (0-↑(distance c a)) := by
  have := range c a
  exact ⟨GuardMeet.transfer (firstRay c a) (fun i h => s i (by omega)),
    GuardMeet.transfer (nextRay c a).2.2 s⟩

end Rule30.Copper.Dart
