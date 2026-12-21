import Rule30.LampStopCarrier29RimQuarterDuetBridgeControl
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRetro

/-! A finite western requirement suffices. Complete the tape in
the proof, then transfer every observation back to the original orbit by
one-sided dependence. The same argument works with either diagnostic. -/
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

namespace Adjust.Quarter.Duet.Bridge.Window
open Rearm (West preload)
open Tap (Working)

def fill (x : Row) (n : Nat) (s : RingScan.Tape) :=
  complete x (n+11) (preload (Sensor.common false) s)

variable {x y : Row} {n r m : Nat} {b : Bool} {s : RingScan.Tape}

theorem preserved (x : Row) (n : Nat) (s : RingScan.Tape) :
    ∀i≥(1:Int)-↑(n+11:Nat),x i=fill x n s i := by
  intro i l
  rw [fill,complete,if_neg (by omega)]

theorem prepared (h : Working x n r b) (s : RingScan.Tape) :
    Working (fill x n s) n r b ∧ West (frame (fill x n s) 8) (n+11)=s := by
  have e := preserved x n s
  have u : Keep (fill x n s) x n := fun i l => (e i (by omega)).symm
  have g := h.reuse u
  have t : read (fill x n s) n=read x n := by
    simp only [read,e (-↑(n+8:Nat)) (by omega),e (-↑(n+9:Nat)) (by omega),
      e (-↑(n+10:Nat)) (by omega)]
  rw [t,h.data.reads] at g
  have f := (Sensor.reads (q:=false) (by intro v;contradiction) g.data (Tap.front g)).1
  exact ⟨g,Rearm.release (by omega) f (completed _ _ _)⟩

theorem forward (a : ∀i≥(1:Int)-↑(n+11:Nat),x i=y i) (stamp force : Bool) :
    ∀i≥(1:Int)-↑(n+11:Nat),
      Mediator.atHigh x n stamp force i=Mediator.atHigh y n stamp force i := by
  have g : ∀i≥(1:Int)-↑(n+11:Nat),
      Mediator.atLabel x n stamp i=Mediator.atLabel y n stamp i := by
    intro i l
    cases stamp
    · exact Ruler.same a _ i l
    rw [Mediator.atLabel,Mediator.atLabel,if_pos rfl,if_pos rfl,Sentry.flip,Sentry.flip,
      Ruler.same a _ _ l]
  have q := Ruler.same g 7
  intro i l
  cases force
  · exact q i l
  rw [Mediator.atHigh,Mediator.atHigh,change,change,if_pos rfl,if_pos rfl,
    Mediator.reset,Mediator.reset,q i l]

theorem enough (h : Working x n r b)
    (e : Agree (West (frame x 8) (n+11)) s m) (stamp force : Bool) :
    ∀i≥(1:Int)-↑(n+11+m:Nat),
      Mediator.atHigh x n stamp force i=Mediator.atHigh (fill x n s) n stamp force i := by
  intro i l
  by_cases u : i≥(1:Int)-↑(n+11:Nat)
  · exact forward (preserved x n s) stamp force i u
  let j := (-i-↑(n+11:Nat)).toNat
  have v := prepared h s
  have f := congrFun (Mediator.west h stamp force) j
  have g := congrFun ((Mediator.west v.1 stamp force).trans v.2) j
  have a := f.trans ((e j (by unfold j;omega)).trans g.symm)
  change Mediator.atHigh x n stamp force (-↑(n+11+j:Nat))=
      Mediator.atHigh (fill x n s) n stamp force (-↑(n+11+j:Nat)) at a
  rw [show -↑(n+11+j:Nat)=i by unfold j;omega] at a
  exact a

end Adjust.Quarter.Duet.Bridge.Window
end Rule30.LampStop.Carrier29.Rim
