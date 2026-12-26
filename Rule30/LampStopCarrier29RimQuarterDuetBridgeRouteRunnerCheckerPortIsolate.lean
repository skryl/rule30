import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortRewind

/-! Literal choices cannot alter the stored program. Each operand
has its own disjoint interval in the original physical configuration. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

variable {s t : RingScan.Tape} {a k i : Nat}

def liveCell (a k : Nat) (b : Bool) (s : RingScan.Tape) := clocked a k (Logic.apply b s)

theorem march (h : (a+k)%29=0) (s : RingScan.Tape) (b : Bool) :
    drop (liveCell a k b s) 763=clocked (7+a) (k+573) s :=
  tile (Logic.pass b) h s 573

theorem block (a k : Nat) (b : Bool) (s t : RingScan.Tape) :
    Agree (liveCell a k b s) (liveCell a k b t) 763 :=
  Agree.undo (m:=763) (s:=Logic.apply b s) (t:=Logic.apply b t)
    (fun _ l => (if_pos l).trans (if_pos l).symm) _

theorem writeLaw (h : (a+k)%29=0) (b c : Bool)
    (u : i<763 → b=c)
    (v : 763≤i → clocked (7+a) (k+573) s (i-763)=clocked (7+a) (k+573) t (i-763)) :
    liveCell a k b s i=liveCell a k c t i := by
  by_cases l : i<763
  · rw [u l];exact block _ _ _ _ _ _ l
  have d := v (by omega)
  rw [←march h s b,←march h t c,drop,drop,Nat.add_sub_of_le (by omega)] at d
  exact d

def panel (p q : Bool) (s : RingScan.Tape) :=
  Logic.apply true (Logic.apply p (Logic.apply true (Logic.apply q s)))

theorem inside (h : (a+k)%29=0) (p q u v : Bool) (s : RingScan.Tape)
    (l : 763≤i → i<1526 → p=u) (r : 2289≤i → i<3052 → q=v) :
    clocked a k (panel p q s) i=clocked a k (panel u v s) i := by
  unfold panel
  apply writeLaw h _ _ (fun _ => rfl)
  intro z
  apply writeLaw (by omega) _ _ (fun _ => l z (by omega))
  intro f
  apply writeLaw (by omega) _ _ (fun _ => rfl)
  intro g
  apply writeLaw (by omega) _ _ (fun _ => r (by omega) (by omega))
  intro _
  rfl

theorem outer (a k : Nat) (s t : RingScan.Tape) :
    Agree (clocked a k (Pilot.setup true s)) (clocked a k (Pilot.setup true t)) 2075 := by
  have h : Agree s t 0 := by intro i l;omega
  have d := h.prep (Pilot.plate true) 645 (Rearm.carrier 5 488)
  have e := (d.prep (Carrier29.word false 5) 715 (Rearm.carrier 10 976)).join
    (Carrier29.word false 0).testBit 715
  exact e.undo _

theorem isolated (L : Nat) (p q u v : Bool) (s : RingScan.Tape)
    (l : 2838≤i → i<3601 → p=u) (r : 4364≤i → i<5127 → q=v) :
    Wall.supplyAt L (inlet p q s) i=Wall.supplyAt L (inlet u v s) i := by
  let b := Feedback.load ([Op.write true,Op.write true]++charges 21)
    (Feedback.close (source (prepared (entry s))))
  let f := 23+5*L
  let g := Wall.boot L
  have e : (f+g)%29=0 := by unfold f g Wall.boot;omega
  change clocked f g (Pilot.setup true (panel p q b)) i=
    clocked f g (Pilot.setup true (panel u v b)) i
  by_cases y : i<2075
  · exact outer _ _ _ _ _ y
  have d := inside (a:=5+(10+f)) (k:=g+976+488) (i:=i-2075) (by omega) p q u v b
    (fun _ _ => l (by omega) (by omega)) (fun _ _ => r (by omega) (by omega))
  rw [←front e,←front e,drop,drop,Nat.add_sub_of_le (by omega)] at d
  exact d

/-- All variable AND inputs are confined to two disjoint 763-cell intervals. -/
theorem outside (w : List Bool) (j : Nat) (p q u v : Bool) (r : Int) (y : Row) (z : Int)
    (l : -3602≤z+shift w r → z+shift w r≤ -2840 → p=u)
    (h : -5128≤z+shift w r → z+shift w r≤ -4366 → q=v) :
    mount w j p q r y z=mount w j u v r y z := by
  rw [mount,mount,Sensor.translate,Sensor.translate,row,row,Wall.startFrom,Wall.startFrom]
  split
  · exact isolated _ _ _ _ _ _ (fun _ _ => l (by omega) (by omega))
      (fun _ _ => h (by omega) (by omega))
  rfl

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
