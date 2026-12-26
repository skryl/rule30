import Rule30.SuccinctBalanceConsume

/-! A common observation time for the four possible input pairs.
We expose the first 56 steps of the third plate including any waiting
time. The two counts are allowed to change the state of the plate,
but do not move these observations in time or space. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 4600000

def phase (k q : Nat) :=
  if 29*k≤q then Tile.internal true (q-29*k)
  else Rings.advance (Rearm.carrier 0 q) (Pilot.plate true)

variable {x : Row} {s : RingScan.Tape} {v : Plan} {w : List Bool}
  {b : Bool} {n t k q : Nat}

theorem gatePhase (h : Machine x n k (Pilot.setup true s)) (l : q≤56) :
    Strip (frame x (976+q)) (n+1430) 645 (phase k q) := by
  obtain ⟨d,c⟩ := boosted (s:=Pilot.load true s) h
  rw [Ruler.add] at c
  have g := Pilot.loaded (b:=true) d.west
  rw [phase,Ruler.add]
  split
  next a =>
    have f := g.wait (Strip.cycle (Pilot.quiet true).1) d.live (Nat.le_refl k)
    have p : Shows (frame (frame x 976) (29*k)) (n+1430) ((Rim.stage 2).take (q-29*k)) := by
      intro i u
      rw [List.getElem_take]
      exact c i (by rw [List.length_take] at u;omega)
    have y := f.apply p
    rw [List.length_take,Nat.min_eq_left (by rw [show (Rim.stage 2).length=56 by decide];omega :
      q-29*k≤(Rim.stage 2).length),←Ruler.add,Nat.add_sub_of_le a] at y
    exact y
  next a =>
    have f : Before (frame x 976) (n+1430) 0 q := fun i u => d.live.prior _ (by omega)
    have y := g.apply f.seen
    rw [show (Rearm.carrier 0 q).length=q by simp [Rearm.carrier]] at y
    exact y

theorem common (h : Tile.first (row v w b) t) (j q d : Nat) (l : q≤56) (e : d<645) :
    let a := v (count w+j)
    run (row v w b) (t+21618*j+10737+q) (-4355-7714*↑j+19+↑q-↑d)=
      (phase (a.1.toNat+a.2.toNat) q).testBit d := by
  have u : 1025≤t := by
    rw [((exactly _ _ _ _).mp h).2]
    unfold whenZero
    omega
  have y := (added (active h j)).2.2.2
  have p := gatePhase (s:=Feedback.load (direct (!(v (count w+j)).1) true)
    (Feedback.close (fourth v (count w+j)))) y l d e
  rw [West,drop,Three.western,←Ruler.add,←Ruler.add,Ruler.frame,
    show t-1019+21618*j+(10780+(976+q))=t+21618*j+10737+q by omega,
    show (-↑(t-1023+29332*j+14666+1430+d:Nat):Int)+↑(t+21618*j+10737+q:Nat)=
      -4355-7714*↑j+19+↑q-↑d by omega] at p
  exact p

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
