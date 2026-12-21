import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteGuard

/-! Absence of both receiver words on an entire
half-line for all time in the absence of the trigger. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

variable {x : Row} {n p r z t : Nat} {v : Tile.Cells} {a b : Bool}

theorem Blank.pads (h : Packed x n p (List.replicate z false))
    (c : Blank x (n+715*z) (p+5*z)) : Blank x n p := by
  induction z generalizing n p with
  | zero => exact c
  | succ z ih =>
    rw [List.replicate_succ] at h
    rw [show n+715*(z+1)=n+715+715*z by omega,show p+5*(z+1)=p+5+5*z by omega] at c
    exact (ih h.2 c).add (guardPad _) h.1

theorem Blank.line (h : Pair.Stack x n p (path r))
    (c : Blank x (n+199+481*r) (p+1+4*r)) : Blank x n p := by
  induction r generalizing n p with
  | zero => exact Blank.add (guardEnd _) h.1 c
  | succ r ih =>
    rw [path,List.replicate_succ,List.cons_append] at h
    rw [show n+199+481*(r+1)=n+481+199+481*r by omega,
        show p+1+4*(r+1)=p+4+1+4*r by omega] at c
    exact (ih h.2 c).add (guardUse _) h.1

theorem idle {o : Pair.Op} (h : Pair.Slot x n p o) (q : Quiet x n p) :
    Quiet x (n+o.span) (p+o.shift) := by
  intro i
  have c := (Pair.quiet (v:=[o]) (t:=i) ⟨h,trivial⟩ (fun j _ => q j)).1.out
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+i+o.shift=p+o.shift+i by omega] at c
  exact c

theorem rest (h : Pair.Stack x n p (path r)) (q : Quiet x n p) :
    Quiet x (n+199+481*r) (p+1+4*r) := by
  induction r generalizing n p with
  | zero => exact idle (o:=.release) h.1 q
  | succ r ih =>
    rw [path,List.replicate_succ,List.cons_append] at h
    rw [show n+199+481*(r+1)=n+481+199+481*r by omega,
        show p+1+4*(r+1)=p+4+1+4*r by omega]
    exact ih h.2 (idle (o:=.use) h.1 q)

theorem Road.blank (g : Road x n r v) (q : Quiet x (n+2838) 16) (t : Nat) :
    Blank (frame x t) (n+2838) (16+t) := by
  have y := Route.rest g.use q
  have u := y.through (u:=space r) (v:=[]) (by rw [List.append_nil];exact g.rest)
  rw [space,List.length_replicate,show n+2838+199+481*r+715*compensate r=n+width r by
    unfold width;omega] at u
  have f := (restore r).1
  have d : Quiet x (n+width r) 23 :=
    fun i => (u i).trans (clock_congr (by omega))
  have z : Blank (frame x t) (n+3037+481*r+715*compensate r) (17+4*r+t+5*compensate r) := by
    rw [show n+3037+481*r+715*compensate r=n+width r by unfold width;omega]
    exact (guardStock g.stock d t).period (by omega)
  have c := (z.pads (Carrier29.quiet (t:=t) g.rest (fun i _ => y i)))
  rw [show 17+4*r+t=16+t+1+4*r by omega] at c
  exact Blank.line (Pair.quiet g.use (t:=t) (fun i _ => q i)) c

theorem quiet (s : Strip x n 2075 (sensor a)) (w : Strip x (n+2075) 763 (code b))
    (q : Quiet x n 23) : Quiet x (n+2838) 16 :=
  (write b).silent w ((sense a).silent s q)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
