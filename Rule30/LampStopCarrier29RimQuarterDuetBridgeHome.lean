import Rule30.LampStopCarrier29RimQuarterDuetBridgeLaunch

/-! Translate once at initialization so every controller reaches
the same stationary detector. The statement covers every tick, including
ticks before the first moving marker and after the appointed observation. -/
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

namespace Adjust.Quarter.Duet.Bridge.Launch
open Rearm (Machine)
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def offset (K M : Nat) (c : Controller) (a : Bank) :=
  Sensor.position (port c a+9717) (final K M c a)
def board (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) :=
  Sensor.translate (raw K M c a w) (offset K M c a)
def home (K M : Nat) (c : Controller) (a : Bank) (t : Nat) (y : Row) :=
  Sensor.translate y (offset K M c a-↑t)
def site (K M : Nat) (c : Controller) (a : Bank) (t n : Nat) : Int :=
  ↑t-↑n-offset K M c a
def alarmDate (K M : Nat) (c : Controller) (a : Bank) := Dock.date (final K M c a)

variable {K M t u k : Nat} {c : Controller} {a : Bank} {w : List Bool} {x : Row}

theorem shifted (K M : Nat) (c : Controller) (a : Bank) (u : Nat) (x : Row) (t : Nat) :
    run (home K M c a u x) t=home K M c a (u+t) (frame x t) := by
  funext i
  rw [home,home,Sensor.move,Sensor.translate,Ruler.frame]
  congr 1
  omega

theorem full (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (t : Nat) :
    run (board K M c a w) t=home K M c a t (frame (raw K M c a w) t) := by
  simpa only [home,Int.natCast_zero,Int.sub_zero,Nat.zero_add] using
    shifted K M c a 0 (raw K M c a w) t

theorem read (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (t n : Nat) :
    run (board K M c a w) t (site K M c a t n)=frame (raw K M c a w) t (-↑n) := by
  rw [full,home,Sensor.translate,site]
  congr 1
  omega

theorem startAt (h : Machine (frame x t) (port c a)
    (code false k) (Chain.closer false (final K M c a))) (l : u+t=after K M c a) :
    Landing.Boundary (home K M c a u x) (final K M c a) (t+moment false 0)
      (!decide (0<k)) := by
  rw [home,show offset K M c a-↑u=↑(t+moment false 0:Nat)-
      ↑(port c a+9717+10:Nat)-Dock.port (final K M c a) by
        unfold offset Sensor.position final;omega]
  exact Chain.reached h

theorem detects (h : Machine (frame x t) (port c a)
    (code false k) (Chain.closer false (final K M c a))) (l : u+t=after K M c a)
    (d : Nat) (r : u≤d) :
    detector.fires (run (home K M c a u x) (d-u)) ↔ d=alarmDate K M c a ∧ k=0 := by
  rw [(startAt h l).detect (k:=u) (by unfold final;omega),Nat.sub_add_cancel r,alarmDate]
  simp

theorem reached (c : Controller) (a : Bank) (h : fits K M w) :
    Landing.Boundary (board K M c a w) (final K M c a) (final K M c a)
      (!decide (0<Return.tally (c.run (live w)) a)) :=
  Chain.reached (delivers c a h).2.2

theorem alarm (c : Controller) (a : Bank) (h : fits K M w) (d : Nat) :
    detector.fires (run (board K M c a w) d) ↔ d=alarmDate K M c a ∧
      Return.tally (c.run (live w)) a=0 := by
  rw [(reached c a h).detect (k:=0) rfl,alarmDate]
  simp

theorem delayed (K M : Nat) (c : Controller) (a : Bank) : trial K M≤alarmDate K M c a := by
  unfold alarmDate Dock.date HiddenTile.Turn.report final after
  omega

theorem common (K M : Nat) (c : Controller) (a : Bank) (w v : List Bool)
    (i : Int) (l : i+offset K M c a≤ -2) : board K M c a w i=board K M c a v i := by
  rw [board,board,Sensor.translate,Sensor.translate,raw,raw,Wall.startFrom,Wall.startFrom,
    if_pos l,if_pos l]

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
