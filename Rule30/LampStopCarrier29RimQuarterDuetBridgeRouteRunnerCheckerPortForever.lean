import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortChannel

/-! One common pair of periodic exteriors covers every count, both operands
and every word of a fixed width. Periodicity of the job stream suffices. -/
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
set_option maxHeartbeats 1350000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

open LampStop.Quint
open Wire.Stream (Feed)
open Diagonal.Packets.Spatial (determines)
open Diagonal.Packets.Ground (right)
variable {i : Nat}

theorem isolated (o L : Nat) (p q u v : Bool) (s : RingScan.Tape)
    (l : 2838≤i → i<3601 → p=u) (r : 4364≤i → i<5127 → q=v) :
    Wall.supplyAt L (inlet o p q s) i=Wall.supplyAt L (inlet o u v s) i := by
  let b := Feedback.load ([Op.write true,Op.write true]++charges (copies o))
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


theorem outside (d : Nat) (w : List Bool) (j : Nat) (p q u v : Bool) (z : Int)
    (l : -3602≤z → z≤ -2840 → p=u)
    (h : -5128≤z → z≤ -4366 → q=v) :
    board d w j p q z=board d w j u v z := by
  rw [board,board,row,row,Wall.startFrom,Wall.startFrom]
  split
  · rfl
  split
  · exact isolated _ _ _ _ _ _ _ (fun _ _ => l (by omega) (by omega))
      (fun _ _ => h (by omega) (by omega))
  rfl

namespace Channel

theorem independent (o : Nat) {w v : List Bool} (e : w.length=v.length)
    (j k : Nat) (p q u z : Bool) (f : Feed) (i : Int) (l : i< -5128) :
    seed o w j p q f i=seed o v k u z f i := by
  rw [seed,seed,row,row,Wall.startFrom,Wall.startFrom,if_pos (by omega),
    if_pos (by omega),sameSize e]
  exact isolated _ _ _ _ _ _ _ (by intros;omega) (by intros;omega)

theorem east (o : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) (i : Int)
    (l : 19+↑(715*(slots w j).length:Nat)≤i) :
    seed o w j p q f i=Wall.eastern 0 i := by
  have e : (pins w).length%7=0 := by simp [pins,Rim.width];omega
  rw [seed,row,
    Wall.rightFrom (j:=11*j) _ _ (by simp [slots];omega) _ l,Wall.eastern,Wall.eastern]
  rw [show (i-↑(715*(pins w).length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

private theorem ground (o : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed)
    (t : Nat) (i : Int) (l : i+↑(ready o w)+2*↑t≤0) :
    Diagonal.Packets.Ground.right (fixed o w j p q f) (ready o w+t) i =
      Diagonal.Packets.Ground.right (Wire.Stream.start f (bit w j p q)) t (i+↑(ready o w)) := by
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run_add,
    Int.natCast_add,←Int.add_assoc]
  apply light_cone
  intro z _ u
  exact initial o w j p q f z (by omega)


theorem periodic (o : Nat) (w : List Bool) {f : Feed} {n d : Nat} (h : Wire.Stream.Repeats f n d) :
    ∃a b : Nat,0<b ∧ ∀v : List Bool,v.length=w.length → ∀j : Nat,∀p q : Bool,
      (∀i : Int,i≤ -↑a → seed o v j p q f i=seed o w 0 false false f i ∧
        seed o v j p q f (i-↑b)=seed o v j p q f i) ∧
      ∀i : Int,19+↑(715*(slots v j).length:Nat)≤i →
        seed o v j p q f i=Wall.eastern 0 i := by
  let r := ready o w+1044*(n+d)+14
  have close (i : Int) (l : i≤ -↑r) :
      Diagonal.Packets.Ground.right (fixed o w 0 false false f) (ready o w+522*(n+d)) i=
      Diagonal.Packets.Ground.right (fixed o w 0 false false f) (ready o w+522*n) (i+↑(730*d:Nat)) := by
    rw [ground o _ _ _ _ _ _ _ (by unfold r at l;omega),
      ground o _ _ _ _ _ _ _ (by unfold r at l;omega),
      show i+↑(730*d:Nat)+↑(ready o w)=i+↑(ready o w)+↑(730*d:Nat) by omega]
    exact h.close _ _ (by unfold r at l;omega)
  have a := h.1
  have g := determines (d:=730*d) (by omega) (t:=ready o w+522*(n+d))
    (s:=ready o w+522*n) (by omega) close
  obtain ⟨u,b,z,_,y⟩ := g.repeats

  refine ⟨r+u+5129+(shift o w).natAbs,b,z,?_⟩
  intro v e j p q
  refine ⟨?_,east _ _ _ _ _ _⟩
  intro i l
  have a := independent o e j 0 p q false false f i (by omega)
  have g := y (i-shift o w) (by omega)
  rw [fixed,Sensor.translate,Sensor.translate,Int.sub_add_cancel,
    show i-shift o w-↑b+shift o w=i-↑b by omega] at g
  refine ⟨a,?_⟩
  rw [independent o e j 0 p q false false f (i-↑b) (by omega),g,a]
end Channel

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
