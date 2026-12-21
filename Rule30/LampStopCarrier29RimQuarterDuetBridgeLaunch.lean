import Rule30.LampStopCarrier29RimQuarterDuetBridgeExecution
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall
import Rule30.LampStopCarrier29RimQuarterDuetBridgeTest
import Rule30.LampStopCarrier29RimQuarterDuetZero

/-! A finite word enters the eastern counter slots. Extra blocks of
406 slots make the old countdown wait 427 rounds per block. The apparatus
to the west of the launch cut depends on the chosen controller, bank and
capacities alone. The countdown remaining at the test is the exact weight
of the word. -/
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

def fits (K M : Nat) (w : List Bool) := 16*w.length≤16*K+406*M
def slots (K M : Nat) (w : List Bool) :=
  copies 16 w ++ List.replicate (16*K+406*M-16*w.length) false
def delay (M : Nat) := 427*M
def origin (K M : Nat) := Wall.boot (16*K)+date true (delay M)
def early (K M : Nat) := origin K M+1
def trial (K M : Nat) := origin K M+8
def port (c : Controller) (a : Bank) := 2+c.width a
def after (K M : Nat) (c : Controller) (a : Bank) := trial K M+c.delay a
def final (K M : Nat) (c : Controller) (a : Bank) := after K M c a+moment false 0
def install (K M : Nat) (c : Controller) (a : Bank) :=
  c.install true (delay M) a (Chain.closer false (final K M c a))
def raw (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) :=
  Wall.startFrom (16*K) (install K M c a) (slots K M w)
def live (w : List Bool) := decide (0<w.count true)
def result (c : Controller) (a : Bank) (w : List Bool) (stamp force : Bool) :=
  Return.tally (c.run (live w ^^ stamp ^^ force)) a
def scene (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) :=
  frame (raw K M c a w) (origin K M)

variable {K M : Nat} {w : List Bool}

theorem size (h : fits K M w) : (slots K M w).length=16*K+203*(2*M) := by
  rw [slots,List.length_append,Rim.width,List.length_replicate]
  unfold fits at h
  omega

theorem count (K M : Nat) (w : List Bool) :
    3416*(2*M)+(slots K M w).count true=code true (delay M+w.count true) := by
  rw [slots,List.count_append,Rim.tally]
  simp [List.count_replicate,code,delay]
  omega

theorem launch (c : Controller) (a : Bank) (h : fits K M w) :
    Machine (frame (raw K M c a w) (Wall.boot (16*K))) 2
      (code true (delay M+w.count true)) (install K M c a) := by
  have g := Wall.launchFrom (install K M c a) _ (size h)
  rw [count] at g
  exact g

theorem working (c : Controller) (a : Bank) (h : fits K M w) :
    Tap.Working (scene K M c a w) 9719 (w.count true) false := by
  have g := (Controller.started (launch c a h) (Nat.le_add_right _ _)).1
  rw [Nat.add_sub_cancel_left] at g
  rw [scene,origin,Ruler.add]
  exact g

theorem executes (c : Controller) (a : Bank) (h : fits K M w) (stamp force : Bool) :
    let y := scene K M c a w
    let z := Mediator.atHigh y 9719 stamp force
    (Sentry.firing (Mediator.atLabel y 9719 stamp) 9719 ↔ (live w ^^ stamp)=false) ∧
    z (-9729)=(live w ^^ stamp ^^ force) ∧
    Machine (frame z (c.delay a)) (port c a)
      (code false (result c a w stamp force)) (Chain.closer false (final K M c a)) := by
  have g := Controller.execute (launch c a h) (Nat.le_add_right _ _) stamp force
  dsimp only at g
  rw [show decide (delay M<delay M+w.count true)=live w by
    unfold live;rw [decide_eq_decide];omega] at g
  rw [scene,origin,Ruler.add]
  exact g

/-- Both working regions appear on the original orbit without either edit. -/
theorem delivers (c : Controller) (a : Bank) (h : fits K M w) :
    let x := raw K M c a w
    (Sentry.firing (frame x (early K M)) 9719 ↔ w.count true=0) ∧
    frame x (trial K M) (-9729)=live w ∧
    Machine (frame x (after K M c a)) (port c a)
      (code false (Return.tally (c.run (live w)) a)) (Chain.closer false (final K M c a)) := by
  have g := executes c a h false false
  dsimp only at g ⊢
  simp only [Mediator.ordinary,Bool.xor_false,result] at g
  rw [early,after,trial,Ruler.add _ _ 1,Ruler.add _ _ (c.delay a),Ruler.add _ _ 8]
  refine ⟨g.1.trans ?_,g.2⟩
  rw [live,decide_eq_false_iff_not]
  omega

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
