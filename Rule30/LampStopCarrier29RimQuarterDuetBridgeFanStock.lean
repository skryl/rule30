import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanMark

/-! Adjacent cells may carry arbitrary data. The twelve
receiver bits are forbidden at every position and every time on
the quiet trajectory. Each unmodified cell after an active input
starts the next lag and can supply its gate to the same fixed site. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

theorem bare (b c : Bool) : ∀r : Fin 29,Mark.clear (Mark.join
    (phaseAt (dawn b) 23 r.val) (phaseAt (dawn c) 23 r.val)) := by
  cases b <;> cases c <;> unfold Mark.clear <;> decide +kernel

abbrev Cells := Nat → Bool

def Fresh (x : Row) (n : Nat) (v : Cells) :=
  ∀j,Strip x (n+3741*j) 3741 (dawn (v j))

def Stock (x : Row) (n : Nat) (v : Cells) :=
  ∀j,Cell x (n+3741*j) (v j)

def lag (v : Cells) : Nat → Nat
  | 0 => 0
  | j+1 => lag v j+cost (v j)

variable {x : Row} {n k t : Nat} {v : Cells}

theorem Fresh.silent (s : Fresh x n v) (q : Quiet x n 23) (j : Nat) :
    Quiet x (n+3741*j) 23 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (initial _).silent (s j) ih

theorem Fresh.all (s : Fresh x n v) (q : Quiet x n 23) (j t : Nat) :
    Strip (frame x t) (n+3741*j) 3741 (phaseAt (dawn (v j)) 23 (t%29)) :=
  (initial _).still (s j) (fun i _ => s.silent q j i)

theorem Fresh.absent (s : Fresh x n v) (q : Quiet x n 23) (j t : Nat) (e : n≤j) :
    ¬Mark.present (frame x t) j := by
  let i := (j-n)/3741
  have h := s.all q i t
  have d := s.all q (i+1) t
  rw [Nat.mul_succ,←Nat.add_assoc] at d
  rw [show j=n+3741*i+(j-n)%3741 by unfold i;omega]
  exact Mark.two h d (bare _ _ ⟨t%29,by omega⟩) (by omega)

theorem Fresh.boot (s : Fresh x n v) (a : Before x n 23 6) :
    Stock (frame x 6) n v := by
  have f (j : Nat) : Before x (n+3741*j) 23 6 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (initial _).carries (s j) ih
  intro j
  exact (initial _).ready (s j) (f j) (wake _)

theorem Stock.move (s : Stock x n v) (l : 2≤n) (g : Arrival x n 0 (29*k)) (j : Nat) :
    Arrival x (n+3741*j) 0 (29*(k+lag v j)) := by
  induction j with
  | zero => simpa [lag]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,lag,←Nat.add_assoc]
    exact (s j).through (by omega) ih

theorem Stock.atCell (s : Stock x n v) (l : 2≤n) (g : Arrival x n 0 (29*k)) (j : Nat) :
    Ready x (n+3741*j) (k+lag v j) (v j) :=
  (s j).opening (by omega) (s.move l g j)

theorem Fresh.live (s : Fresh x n v) (l : 2≤n)
    (a : Arrival x n 23 (6+29*k)) (j : Nat) :
    Ready (frame x 6) (n+3741*j) (k+lag v j) (v j) :=
  (s.boot (fun i h => a.prior i (by omega))).atCell l (Rearm.ready a) j

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
