import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteVector

/-! One physical background pair for arbitrary word sizes.
Adding 203 operand positions preserves both exterior phases. All
first replies are at the same receiver, independently of capacity. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus

def capacity (k : Nat) := 1+203*k
def displacement (k : Nat) := 22087+2085825*k

theorem phase (k : Nat) :
    boot (uses (capacity k))=55245+5237400*k ∧
    width (uses (capacity k))=77332+7323225*k := by
  have e : compensate (uses (capacity k))=3 := by
    unfold compensate uses capacity
    omega
  unfold boot width
  rw [e]
  unfold uses capacity
  omega

theorem location (k : Nat) (z : Bank) (w : List Bool) (a b fire : Bool) (i : Int) :
    start (capacity k) z w a b fire i=
      board a b (uses (capacity k)) (cells (capacity k) (pack z w.length))
        (slots (capacity k) w) fire (i-↑(displacement k)) := by
  rw [start,station,Sensor.translate,(phase k).1,(phase k).2]
  congr 1
  unfold displacement
  omega

theorem right (k : Nat) (z : Bank) (w : List Bool) (a b fire : Bool) (i : Int)
    (h : 19+↑(displacement k)+↑(715*(slots (capacity k) w).length:Nat)≤i) :
    start (capacity k) z w a b fire i=Wall.eastern 0 (i-22087) := by
  rw [location,Route.right _ _ _ _ _ (length (capacity k) w) _ (by omega)]
  unfold Wall.eastern displacement
  rw [show (i-↑(22087+2085825*k:Nat)-↑(715*0:Nat)+1)%35=
      (i-22087-↑(715*0:Nat)+1)%35 by omega]

theorem left (k : Nat) (z : Bank) (w : List Bool) (a b fire : Bool) (i : Int)
    (l : i≤ -55247-↑(5237400*k:Nat)-
        ↑(3741*(span (capacity k)*(46*w.length+z.length)):Nat)) :
    start (capacity k) z w a b fire i=Tile.Board.west Tile.Board.ordinary (-i-55247).toNat := by
  have g (j : Nat) (h : span (capacity k)*(46*w.length+z.length)≤j) :
      cells (capacity k) (pack z w.length) j=true := by
    apply beyond
    simpa only [pack,List.length_append,List.length_replicate] using h
  rw [location,Route.left _ _ _ _ _ g _ (by rw [(phase k).2];unfold displacement;omega),
       (phase k).2]
  unfold Tile.Board.west Tile.Board.ordinary displacement
  rw [show (-(i-↑(22087+2085825*k:Nat))-2-↑(77332+7323225*k:Nat)).toNat%3741=
    (-i-55247).toNat%3741 by omega]

theorem trigger (d : Nat) (z : Bank) (w : List Bool) (a b : Bool) (i : Int) :
    let δ : Int := ↑(boot (uses d))-↑(width (uses d))
    let j := Tile.Board.pin (slots d w)-δ
    start d z w a b true i=(if i=j then false else start d z w a b false i) ∧
    start d z w a b false j=true := by
  let δ : Int := ↑(boot (uses d))-↑(width (uses d))
  let j := Tile.Board.pin (slots d w)-δ
  have h := Tile.Board.control (cells d (pack z w.length)) (slots d w) (i+δ)
  simp only [show i+δ=Tile.Board.pin (slots d w) ↔ i=j by unfold j;omega] at h
  change board a b _ _ _ true (i+δ)=(if i=j then false else board a b _ _ _ false (i+δ)) ∧
    board a b _ _ _ false (j+δ)=true
  rw [show j+δ=Tile.Board.pin (slots d w) by unfold j;omega,
    Route.east _ _ _ _ _ _ (Tile.Board.pin (slots d w)) (by unfold Tile.Board.pin;omega)]
  refine ⟨?_,h.2⟩
  by_cases u : -1≤i+δ
  · rw [Route.east _ _ _ _ _ _ (i+δ) u,Route.east _ _ _ _ _ _ (i+δ) u]
    exact h.1
  rw [if_neg (show i≠j by unfold j Tile.Board.pin;omega),board,board,if_pos (by omega),
    if_pos (by omega)]

theorem disabled (d : Nat) (z : Bank) (w : List Bool) (a b : Bool) (t : Nat) :
    ¬Tile.answer (run (start d z w a b false) t) :=
  Route.silent a b (uses d) _ (length d w) (by unfold uses;omega) t

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus
end Rule30.LampStop.Carrier29.Rim
