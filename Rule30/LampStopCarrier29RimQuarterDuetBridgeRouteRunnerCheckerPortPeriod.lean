import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortIsolate

/-! A single eventually periodic pair of backgrounds covers the entire
unbounded count, both operands and every word of a fixed width. The
western period may depend on the installed stream and the width. -/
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

open LampStop.Quint
open Wire.Stream (Feed)
open Diagonal.Packets.Spatial (determines)
namespace Stream
open Diagonal.Packets.Ground (right)

/-- There is one common western continuation for the entire input family.
Even changing the AND operands affects only their own earlier strips. -/
theorem independent {w v : List Bool} (e : w.length=v.length)
    (j k : Nat) (p q u z : Bool) (f : Feed) (i : Int) (l : i+shift w 36< -5128) :
    seed w j p q f i=seed v k u z f i := by
  refine Eq.trans (b:=seed w j u z f i) ?_ ?_
  · exact outside w j p q u z 36 _ i (by omega) (by omega)
  exact shared e j k u z 36 _ i (by omega)

private theorem ground (w : List Bool) (j : Nat) (p q : Bool) (f : Feed)
    (t : Nat) (i : Int) (l : i+↑(ready w)+2*↑t≤0) :
    Diagonal.Packets.Ground.right (seed w j p q f) (ready w+t) i =
      Diagonal.Packets.Ground.right (Wire.Stream.start f (bit w j p q)) t (i+↑(ready w)) := by
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run_add,
    Int.natCast_add,←Int.add_assoc]
  apply light_cone
  intro z _ u
  exact initial w j p q f z (by omega)

theorem periodic (w : List Bool) {f : Feed} {n d : Nat} (h : Wire.Stream.Repeats f n d) :
    ∃a b : Nat,0<b ∧ ∀v : List Bool,v.length=w.length → ∀j : Nat,∀p q : Bool,
      (∀i : Int,i≤ -↑a → seed v j p q f i=seed w 0 false false f i ∧
        seed v j p q f (i-↑b)=seed v j p q f i) ∧
      ∀i : Int,19+↑(715*(slots v j).length:Nat)≤i+shift w 36 →
        seed v j p q f i=Wall.eastern 0 (i+shift w 36) := by
  let r := ready w+1044*(n+d)+14
  have close (i : Int) (l : i≤ -↑r) :
      Diagonal.Packets.Ground.right (seed w 0 false false f) (ready w+522*(n+d)) i=
      Diagonal.Packets.Ground.right (seed w 0 false false f) (ready w+522*n) (i+↑(730*d:Nat)) := by
    rw [ground _ _ _ _ _ _ _ (by unfold r at l;omega),
      ground _ _ _ _ _ _ _ (by unfold r at l;omega),
      show i+↑(730*d:Nat)+↑(ready w)=i+↑(ready w)+↑(730*d:Nat) by omega]
    exact h.close _ _ (by unfold r at l;omega)
  have a := h.1
  have g := determines (d:=730*d) (by omega) (t:=ready w+522*(n+d))
    (s:=ready w+522*n) (by omega) close
  obtain ⟨u,b,z,_,y⟩ := g.repeats
  refine ⟨r+u,b,z,?_⟩
  intro v e j p q
  have eq : shift v 36=shift w 36 := by unfold shift mark event origin;rw [sameSize e]
  constructor
  · intro i l
    have h₁ : i+shift v 36< -5128 := by
      rw [eq]
      unfold r ready at l
      unfold shift mark
      omega
    have a₁ := independent e j 0 p q false false f i h₁
    refine ⟨a₁,?_⟩
    rw [independent e j 0 p q false false f (i-↑b) (by omega),a₁,y i (by omega)]
  intro i l
  rw [←eq] at l ⊢
  exact east _ _ _ _ _ _ _ l

end Stream

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
