import Rule30.LampStopCarrier29RimQuarterDuetBridgePeriod
import Rule30.LampStopCarrier29RimQuarterDuetBridgeStride

/-! Periodic continuation is used only to bound the return time.
Below the true countdown each continued ray agrees with the physical row,
including the step of the zero test. No ray is supplied from outside. -/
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

namespace Adjust.Quarter.Duet.Bridge.Mixed
open Tap (Working)
open Stride (sectionAt)

/-- Extend just the two driving sequences at period 928. -/
def lane (x : Row) (n : Nat) : Nat → Nat → Bool
  | i,0 => x (-↑(n+9+i:Nat))
  | i,t+1 =>
    if i<2 then frame x ((t+1)%928) (-↑(n+9+i:Nat))
    else lane x n i t ^^ (lane x n (i-1) t || lane x n (i-2) t)
termination_by _ t => t

variable {n r t i h k : Nat} {x : Row} {b : Bool}

theorem follows (x : Row) (n : Nat) : Stride.Follows (lane x n) := by
  intro i
  funext t
  rw [Transit.Time.change,lane,if_neg (by omega),Transit.Time.join]
  simp only [Nat.add_sub_cancel]
  exact (show ∀a b : Bool,((a ^^ b) ^^ a)=b by decide) _ _

theorem input (x : Row) (n t : Nat) (g : i<2) :
    lane x n i t=frame x (t%928) (-↑(n+9+i:Nat)) := by
  cases t with
  | zero => rw [lane,show 0%928=0 by rfl,Ruler.origin]
  | succ t => rw [lane,if_pos g]

theorem actual (a : Working x n r b) (l : t≤464*r) (i : Nat) :
    lane x n i t=frame x t (-↑(n+9+i:Nat)) := by
  induction t generalizing i with
  | zero => rw [lane,Ruler.origin]
  | succ t ih =>
    by_cases g : i<2
    · have z := (Period.base a).multiple ((t+1)/928)
      have h : 928*((t+1)/928)+(t+1)%928=t+1 := by omega
      have v := z ((t+1)%928) (by omega) (9+i) (by omega)
      rw [h,←Nat.add_assoc] at v
      exact (input x n _ g).trans v.symm
    rw [lane,if_neg g,ih (by omega),ih (by omega),ih (by omega),Three.drift x t,
      show -↑(n+9+i:Nat)+1= -↑(n+9+(i-1):Nat) by omega,
      show -↑(n+9+i:Nat)+2= -↑(n+9+(i-2):Nat) by omega]

theorem starter (x : Row) (n h k : Nat) (l : 31+k<2^(5+h)) :
    Stride.Ready (lane x n) 29 0 (5+h) (0+k) := by
  have z (i : Nat) (g : i≤1) (j : Nat) :
      Transit.Time.Repeat (sectionAt (lane x n i) 29 j) (2^5) := by
    intro t
    rw [sectionAt,sectionAt,input _ _ _ (by omega),input _ _ _ (by omega),
      show (j+29*(t+2^5))%928=(j+29*t)%928 by omega]
  refine ⟨fun i g j => ((z i g j).cap).period (by omega),31,by omega,?_⟩
  exact fun j => (z _ (by decide) j).cap

theorem strip (a : Working x n r b) (l : 31+k<2^(5+h)) :
    Period.Recurs x n r (2*k) (928*2^(h+k)) := by
  have e := (starter x n h k l).extend k (follows x n)
  intro t g i v
  by_cases z : i<11
  · exact (Period.base a).multiple _ _ g i z
  have q := e.shift (i-9) (by omega) t
  rw [show 29*2^(5+h+k)=928*2^(h+k) by
        rw [Nat.add_assoc,Nat.pow_add,←Nat.mul_assoc],
      actual a g,actual a (by omega),show n+9+(i-9)=n+i by omega] at q
  exact q

def rounds (h k j : Nat) := 2*(2^(h+k)*j)

theorem returns (a : Working x n r b) (l : 31+k<2^(5+h)) (j : Nat)
    (g : rounds h k j≤r) :
    let z := frame x (464*rounds h k j)
    Working z n (r-rounds h k j) b ∧ Period.Same (frame z 8) (frame x 8) (n+11) (2*k) := by
  have f := Tap.ahead (j:=2^(h+k)*j) a g
  have w := (strip a l).multiple j
  rw [show 928*2^(h+k)*j=464*rounds h k j by
    rw [rounds,←Nat.mul_assoc,Nat.mul_assoc 928]] at w
  have u := w 0 (by omega)
  rw [Nat.add_zero,Ruler.origin] at u
  have q : Period.Same (frame x (464*rounds h k j)) x (n+11) (2*k) := by
    intro i v
    rw [Nat.add_assoc]
    exact u _ (by omega)
  have y {x : Row} {s : Nat} (e : Working x n s b) :
      Shows x (n+11) (Sensor.common false) :=
    (Sensor.reads (q:=false) (by intro g;contradiction) e.data (Tap.front e)).1
  exact ⟨f,q.run (y f) (y a)⟩

end Adjust.Quarter.Duet.Bridge.Mixed
end Rule30.LampStop.Carrier29.Rim
