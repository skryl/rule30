import Rule30.LampStopCarrier29RimQuarterDuetBridgePrior
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWatch
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall
import Rule30.LampStopCarrier29RimQuarterDuetBridgeTest

/-! Literal inputs trigger a late instruction followed by a stationary
alarm. All words of the permitted length have one common setup. The old
register always performs its entire pending countdown. Its first moving
label is at the installed trial just for zero tally. That decision is the
input to a fresh physical count before the alarm. -/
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
namespace Release
open Rearm (Machine)
open Epoch (identity)
open Appointment (prepare)

def fits (M : Nat) (w : List Bool) := 32*w.length≤4060*M
def slots (M : Nat) (w : List Bool) := copies 32 w ++ List.replicate (4060*M-32*w.length) false
def delay (M : Nat) := 4270*M
def count (M : Nat) (w : List Bool) := delay M+2*w.count true
def trial (M : Nat) := 6+moment true (delay M)
def ready (M : Nat) := trial M+cost identity
def final (M : Nat) := ready M+moment false 0
def after := 2+span identity
def install (M : Nat) :=
  prepare true (delay M) identity (Chain.closer false (final M))
def raw (M : Nat) (w : List Bool) := Wall.startFrom 0 (install M) (slots M w)
def live (w : List Bool) := decide (0<w.count true)
def probe (M : Nat) (w : List Bool) (edit : Bool) :=
  change (frame (raw M w) (trial M)) 9719 edit

variable {M : Nat} {w : List Bool}

theorem length (h : fits M w) : (slots M w).length=0+203*(20*M) := by
  rw [slots,List.length_append,Rim.width,List.length_replicate]
  unfold fits at h
  omega

theorem tally (M : Nat) (w : List Bool) :
    3416*(20*M)+(slots M w).count true=code true (count M w) := by
  rw [slots,List.count_append,Rim.tally]
  simp [code,count,delay,List.count_replicate]
  omega

theorem launch (h : fits M w) :
    Machine (frame (raw M w) 6) 2 (code true (count M w)) (install M) := by
  have g := Wall.launchFrom (install M) _ (length h)
  rw [tally] at g
  exact g

theorem first (h : fits M w) :
    Sentry.First (raw M w) 9719 (Sentry.date (count M w)) := by
  have g := Appointment.phases (launch h)
  rw [Sensor.seed,rounds,if_pos (by unfold delay;omega)] at g
  obtain ⟨_,u,_⟩ := attached
    (s:=Sensor.install false true (delay M)
      (receiver (Return.body (expand identity) (Chain.closer false (final M))))) (launch h)
  exact Sentry.watched u g (by unfold count delay;omega)

theorem clock (M : Nat) (w : List Bool) :
    Sentry.date (count M w)+7=trial M+928*w.count true := by
  unfold Sentry.date count trial moment date
  have a : base true=6922 := rfl
  omega

theorem due (h : fits M w) :
    Sentry.firing (frame (raw M w) (trial M-7)) 9719 ↔ w.count true=0 := by
  have f := first h
  have e := clock M w
  have l : 7≤trial M := by unfold trial moment;omega
  constructor
  · intro g
    by_cases q : w.count true=0
    · exact q
    exact False.elim (f.quiet _ (by omega) g)
  intro q
  rw [show trial M-7=Sentry.date (count M w) by omega]
  exact f.hit

theorem pending (h : fits M w) :
    Tap.Working (frame (raw M w) (trial M-8)) 9719 (2*w.count true) false := by
  have g := (Appointment.seated (launch h) (by unfold count;omega)).working
  rw [←Ruler.add,show count M w-delay M=2*w.count true by unfold count;omega] at g
  rw [show trial M-8=6+date true (delay M) by unfold trial moment;omega]
  exact g

theorem action (h : fits M w) (edit : Bool) :
    let b := live w ^^ edit
    let y := probe M w edit
    y (-9729)=b ∧
    Machine (frame y (cost identity)) after
      (code false b.toNat) (Chain.closer false (final M)) := by
  have z := Appointment.outcome (launch h) (by unfold count;omega) edit
  dsimp only at z
  rw [←Ruler.add,Epoch.one,show decide (delay M<count M w)=live w by
    unfold live count;rw [decide_eq_decide];omega] at z
  exact z

theorem second (h : fits M w) :
    frame (raw M w) (trial M) (-9729)=live w ∧
    Machine (frame (raw M w) (ready M)) after
      (code false (live w).toNat) (Chain.closer false (final M)) := by
  have g := action h false
  dsimp only at g
  rw [Bool.xor_false] at g
  rw [ready,Ruler.add]
  exact g

theorem repeated (h : fits M w) {j i : Nat} (e : delay M=Epoch.scale identity*j) (l : i<j) :
    let t := 6+(Epoch.start true identity i+8)
    frame (raw M w) t (-9729)=true ∧
    Arrival (frame (raw M w) (t+cost identity)) after 0 (29*code false 1) := by
  have u := launch h
  rw [install,e] at u
  have v := Appointment.early u (by rw [←e];unfold count;omega) l
  dsimp only at v
  rw [Epoch.one,←Ruler.add,←Ruler.add,
    ←Nat.add_assoc 6 (Epoch.start true identity i+8) (cost identity)] at v
  exact v

end Release
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
