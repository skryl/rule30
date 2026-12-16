import Rule30.MovingReelFiniteInstall

/-! The final release lies beyond the cone of every requested reception. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
variable (d : Dock) (k : Nat) (v : Bool)

theorem same (i : Int) (l : -1800-↑(launch d k)≤i) :
    seed d k v i=d.initialRow v i := by
  refine Edge.previous (finite d k v) (d.finite v) (a:=-1800-↑(launch d k))
    (t:=d.time) ?_ i l
  intro j r
  rw [Ruler.frame,Ruler.frame,mounted,d.mounted,board]
  split
  · rename_i z
    rw [Dock.board,if_pos z]
    refine Mint.loadSame .start (route.pins k d.m) _ ?_ (by omega)
    unfold launch lead at r
    unfold Dock.pin dest at *
    omega
  rfl

theorem cone (t : Nat) (i : Int) (l : t≤launch d k+800) (g : -958≤i) :
    run (seed d k v) t i=run (d.initialRow v) t i :=
  light_cone (fun j r _ => same d k v j (by omega))

theorem flip : Rightmost (Ruler.frame (seed d k v) d.r.period) (seed d k v) d.head := by
  refine Copper.GuardMeet.transfer (d.flip v) ?_
  intro i l
  apply same
  unfold Dock.head Dock.pin dest at l
  unfold launch lead
  omega

theorem before (t : Nat) (l : t≤launch d k+700) :
    (Short.token.fires (run (seed d k v) t) ↔
      Short.token.fires (run (d.initialRow v) t)) ∧
    (Short.hit (seed d k v) t ↔ Short.hit (d.initialRow v) t) := by
  rw [Short.holds,Short.holds]
  constructor
  · unfold Packet.Has
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    rw [cone d k v _ _ (by omega) (by omega)]
  unfold Short.hit Short.Matches
  refine forall_congr' fun j => ?_
  dsimp only
  rw [cone d k v _ _ (by omega) (by omega)]

theorem after (t : Nat) (l : launch d k+700<t) : ¬Short.hit (seed d k v) t := by
  intro a
  have z : Short.Matches (Nine.beat (departure
      (Retry.table (phase (initial v) k).readout.tally))) (t-launch d k) := by
    intro j
    have r := (released d k v).beat (t-launch d k+j.val)
    rw [view_run,view,←run_add,show (-863:Int)+ -85= -948 by decide,
      show launch d k+(t-launch d k+j.val)=t+j.val by omega] at r
    exact r.symm.trans (a j)
  have p := ((Short.unique _ _).mp z).2
  omega

end Finite
end Retry
end Rule30.MovingReel
