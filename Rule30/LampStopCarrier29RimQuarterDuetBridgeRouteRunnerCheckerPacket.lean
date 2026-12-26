import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerTrack

/-! The computed low bit is a command. The next
Rule 30 step launches either of two packets into the same interval.
No externally changed cell is needed to select their polarities. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
open Meter (strip)
variable {x : Row} {n j i k r m : Nat} {s : RingScan.Tape} {a b d : Bool}

structure Ready (x : Row) (n j : Nat) (a d b : Bool) : Prop where
  signal : trit x n 0=if a then hot else cold
  hold : frame x 1 (1-↑n)=false
  start : strip x n 0=true
  clear : ∀r,0<r → r<j → strip x n r=false
  data : strip x n j=d
  target : strip x n (j+1)=b

theorem ready (l : 2≤n) (e : Output x n k) (g : West x n=prepared s)
    (u : Arithmetic.Agree (tap i+1) s Meter.seed) (h : laps k=2^i*r) (w : 5≤tap i) :
    Ready (frame x (date k)) n (tap i) (low k) (low r)
      (strip (frame x (date k)) n (tap i+1)) := by
  have z := e.active 0 (by cases low k <;> decide)
  have y : Arithmetic.Agree (tap i+1) (strip (frame x (date k)) n) (state (2^i*r)) := by
    rw [atTime l e g,h]
    exact (lawful.power _).preserve u
  have f := raw i r
  refine ⟨z.trans (by cases low k <;> rfl),?_,?_,?_,?_,rfl⟩
  · rw [←Ruler.add]
    exact e.first.2.2
  · exact (y _ (by omega)).trans (f.1 0 (by omega))
  · intro t v p
    rw [y _ (by omega),f.1 t p,Meter.seed,decide_eq_false (by omega)]
  rw [y _ (by omega),f.2,Meter.seed,decide_eq_false (by omega),Bool.false_xor]

theorem Ready.fire (h : Ready x n j a d b) (l : 5≤j) :
    Meter.Packet.Held (frame x 1) n j a d b := by
  obtain ⟨q,e,z,u,v,w⟩ := h
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · change fst (frame x 1) n=_
    rw [(Checker.step x n a q).1]
    change (strip x n 0 ^^ a)=_
    rw [z];simp
  · rw [Meter.Packet.low,u _ (by decide) (by omega),z];rfl
  · rw [Meter.Packet.tick _ _ 0,u _ (by decide) (by omega),
      u _ (by decide) (by omega),z];rfl
  · intro r p m
    rw [show r=r-2+2 by omega,Meter.Packet.tick,
      u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega)]
    rfl
  · rw [show j=j-2+2 by omega,Meter.Packet.tick,show j-2+2=j by omega,v,
      u _ (by omega) (by omega),u _ (by omega) (by omega)]
    simp
  rw [show j+1=j-1+2 by omega,Meter.Packet.tick,show j-1+2=j+1 by omega,
    show j-1+1=j by omega,w,v,u _ (by omega) (by omega)]
  simp

theorem Ready.even (h : Ready x n (6+2*m) a d b) :
    strip (frame x (m+5)) n (7+2*m)=(b ^^ decide (m%2=0) ^^ (a && !d)) := by
  rw [show 6+2*m=5+2*m+1 by omega] at h
  have f := ((h.fire (by omega)).release (by omega)).write
  rw [Meter.Packet.right,←Ruler.add,←Ruler.add,
    show 1+(1+(m+3))=m+5 by omega,show 6+2*m+1=7+2*m by omega] at f
  exact f

theorem Ready.odd (h : Ready x n (5+2*m) a d b) :
    strip (frame x (m+4)) n (5+2*m)=(d ^^ decide (m%2=1) ^^ a) := by
  rw [show 5+2*m=4+2*m+1 by omega] at h
  have f := ((h.fire (by omega)).release (by omega)).select
  rw [Meter.Packet.right,←Ruler.add,←Ruler.add,
    show 1+(1+(m+2))=m+4 by omega,show 4+2*m+1=5+2*m by omega] at f
  exact f
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
