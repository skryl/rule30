import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanTile

/-! One cell on a single unmodified orbit. Before the
old count expires, the gate stays low. At expiry the new marker
controls the next unit of charge. No maximum lag is assumed. -/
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
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

variable {x : Row} {n k : Nat} {b : Bool}

structure Ready (x : Row) (n k : Nat) (b : Bool) : Prop where
  lead : Before x (n+2075) 15 976
  entry : Arrival (frame x 976) (n+1430) 0 (29*k)
  data : Shows (frame (frame x 976) (29*k)) (n+1430) (stage 2)
  gate : Strip (frame x 976) (n+1430) 645 (plate b)

theorem Cell.opening (g : Cell x n b) (l : 2≤n) (a : Arrival x n 0 (29*k)) :
    Ready x n k b := by
  have u := g.pads.1
  have d : Arrival x (n+1430) 10 (976+29*k) := by
    have h := (a.through (u:=[false,false]) (v:=[]) l u).1
    rw [show Carrier29.cost [false,false]=976 by decide,Nat.add_comm (29*k)] at h
    exact h
  have v : Before x (n+1430) 10 976 := fun i h => d.prior i (by omega)
  have f := Rim.amplify (i:=0) (r:=2) l a.active (a.packed u) (by decide)
  rw [←Ruler.add,Nat.add_comm (29*k),Ruler.add] at f
  have y := g.part (i:=1430) (m:=645) (by decide)
  exact ⟨(frontPass b).carries y v,Rearm.ready d,f,(frontPass b).ready y v (positions b).1⟩

theorem Ready.output (g : Ready x n k b) (j : Nat) (h : j≤k) :
    frame x (1019+29*j) (-↑(n+1492:Nat))=(decide (j=k) && b) := by
  rw [show 1019+29*j=976+(29*j+43) by omega,Ruler.add]
  exact Pilot.output (by omega) g.entry g.gate h

theorem Ready.state (g : Ready x n k b) :
    Strip (frame x (1019+29*k)) (n+1489) 586 (Pilot.state b) := by
  have f := Pilot.raised (by omega) g.data
    (g.gate.wait (Strip.cycle (Pilot.quiet b).1) g.entry (Nat.le_refl k))
  rw [show 1019+29*k=976+29*k+43 by omega,Ruler.add,Ruler.add]
  exact f.2.1

theorem Ready.live (g : Ready x n k b) :
    Pair.Signal x (n+2075) 15 (1464+29*k) (some b) := by
  rw [show 1464+29*k=976+(488+29*k) by omega]
  exact compose 15 976 5 g.lead (by decide) (launch (by omega) g.entry g.data g.gate)

theorem Ready.diagnostic (g : Ready x n k b) (e : Bool) :
    Pair.Signal (flip (frame x (1019+29*k)) (n+1430) e) (n+2075) 48 445 (some (b ^^ e)) := by
  have z := (departure (by omega) g.entry g.data g.gate).2 e
  rw [tested,←Ruler.add,show 976+(29*k+43)=1019+29*k by omega] at z
  exact z

def cost (b : Bool) := 91+b.toNat

theorem Cell.through (g : Cell x n b) (l : 2≤n) (a : Arrival x n 0 (29*k)) :
    Arrival x (n+3741) 0 (29*(k+cost b)) := by
  have e := (g.opening l a).live
  have y := g.part (i:=2075) (m:=951) (by decide)
  have v := Pay.pass (by omega) e y (rearPass b) (by
    rw [show (1464+29*k)%29=1464%29 by omega]
    exact (positions b).2) (by omega)
  have h := v.next (by omega) g.pads.2
  rw [show 1464+29*k+Pay.age b+charge false=29*(k+cost b) by
    unfold cost Pay.age charge;rw [show false.toNat=0 by rfl];omega] at h
  refine ⟨by omega,?_,h.active⟩
  intro r u
  exact (h.prior r u).trans (clock_congr (by omega))

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
