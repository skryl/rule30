import Rule30.LampStopCarrier29RimQuarterDuetBridgeStock

/-! Locality for finite portions of a loaded counter. A completion of a
prefix is used only to apply an existing theorem. Every observation is
then transported to the original Rule 30 orbit by the light cone. -/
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

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West)

def complete (x : Row) (n : Nat) (s : RingScan.Tape) : Row := fun i =>
  if i≤ -↑n then s (-i-↑n).toNat else x i

structure Partial (x : Row) (n k : Nat) (s : RingScan.Tape) (m : Nat) : Prop where
  space : 2≤n
  live : Arrival x n 0 (29*k)
  west : Agree (West x n) s m

variable {x y : Row} {n k m t : Nat} {s : RingScan.Tape}

theorem completed (x : Row) (n : Nat) (s : RingScan.Tape) :
    West (complete x n s) n=s := by
  funext j
  change complete x n s (-↑(n+j:Nat))=_
  rw [complete,if_pos (by omega),
    show (-(-↑(n+j:Nat))-↑n:Int).toNat=j by omega]

theorem localCopy (h : Agree (West x n) s m) :
    ∀i≥(1:Int)-↑(n+m:Nat),x i=complete x n s i := by
  intro i l
  unfold complete
  split
  · have g := h (-i-↑n).toNat (by omega)
    change x (-↑(n+(-i-↑n).toNat:Nat))=_ at g
    rwa [show (-↑(n+(-i-↑n).toNat:Nat):Int)=i by omega] at g
  rfl

theorem Partial.finish (h : Partial x n k s m) :
    Machine (complete x n s) n k s :=
  ⟨h.space,Meter.same h.live (fun _ l => (if_neg (by omega))),completed _ _ _⟩

theorem restrict (u : ∀i≥(1:Int)-↑(n+m:Nat),x i=y i)
    (h : Machine (frame y t) n k s) :
    Partial (frame x t) n k s m := by
  have f := Ruler.same u t
  refine ⟨h.space,Meter.same h.live (fun _ l => f _ (by omega)),?_⟩
  intro i l
  change frame x t (-↑(n+i:Nat))=_
  rw [f _ (by omega)]
  exact congrFun h.west _

theorem Partial.first (h : Partial x n k s m) (u : Nat) (l : u≤k) :
    frame x (29*u) (1-↑n)=decide (u=k) :=
  Rearm.pulse_first h.live u l

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
