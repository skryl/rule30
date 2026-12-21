import Rule30.LampStopCarrier29RimQuarterDuetBridgeRelease

/-! On the translated orbit, a moving label is present at the trial
just when a stationary all-time detector later fires. The late operand
between them controls a fresh instruction and the detector. The initial
eastern and western periods and their phases are independent of the
duration of the wait as well as the input. -/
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
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)
open Epoch (identity)

def offset (M : Nat) := Sensor.position (after+9717) (final M)
def board (M : Nat) (w : List Bool) := Sensor.translate (raw M w) (offset M)
def site (M t i : Nat) := (↑t:Int)-↑(9719+i:Nat)-offset M
def label (M : Nat) (x : Row) (t : Nat) :=
  ∀i<11,run x t (site M t i)=Sentry.symbol.testBit i
def alarmDate (M : Nat) := Dock.date (final M)
def eastern (i : Int) := Wall.eastern 0 (i+offset 0)
def western (i : Int) := decide (i%2=0)
def home (M : Nat) := site M (trial M) 10
def switched (M : Nat) (w : List Bool) : Row := fun i =>
  if i=home M then !(run (board M w) (trial M) i) else run (board M w) (trial M) i
def experiment (M : Nat) (w : List Bool) (t : Nat) :=
  if t<trial M then run (board M w) t else run (switched M w) (t-trial M)

variable {M : Nat} {w : List Bool}

theorem transported (M : Nat) (w : List Bool) (t : Nat) (i : Int) :
    run (board M w) t (i+↑t-offset M)=frame (raw M w) t i := by
  rw [board,Sensor.move,Int.sub_add_cancel,Ruler.frame]

theorem moving (M : Nat) (w : List Bool) (t : Nat) :
    label M (board M w) t ↔ Sentry.firing (frame (raw M w) t) 9719 := by
  unfold label Sentry.firing Data
  have q (i : Nat) : site M t i= -↑(9719+i:Nat)+↑t-offset M := by unfold site;omega
  simp only [q,transported]

theorem onset (h : fits M w) :
    let d := Sentry.date (count M w)
    label M (board M w) d ∧ ∀t<d,¬label M (board M w) t := by
  have g := first h
  exact ⟨(moving _ _ _).mpr g.hit,fun t l q => g.quiet t l ((moving _ _ _).mp q)⟩

theorem known (h : fits M w) :
    run (board M w) (trial M) (home M)=live w := by
  rw [home,site,show (↑(trial M):Int)-↑(9719+10:Nat)= -9729+↑(trial M) by omega,
    transported]
  exact (second h).1

theorem reached (h : fits M w) :
    Landing.Boundary (board M w) (final M) (final M) (!live w) := by
  have z := Chain.reached (second h).2
  rw [show decide (0<(live w).toNat)=live w by cases live w <;> decide] at z
  exact z

theorem alarm (h : fits M w) (t : Nat) :
    detector.fires (run (board M w) t) ↔ t=alarmDate M ∧ w.count true=0 := by
  rw [(reached h).detect (k:=0) rfl]
  have g : (!live w)=true ↔ w.count true=0 := by
    unfold live
    rw [show ∀b : Bool, ((!b)=true ↔ b=false) by decide,decide_eq_false_iff_not]
    omega
  rw [g]
  rfl

theorem recognizes (h : fits M w) (t : Nat) :
    detector.fires (run (board M w) t) ↔
      t=alarmDate M ∧ label M (board M w) (trial M-7) := by
  rw [moving,due h,alarm h]

theorem remaining (M : Nat) :
    final M=trial M+(cost identity+moment false 0) := by rw [final,ready,Nat.add_assoc]

theorem changed (M : Nat) (w : List Bool) :
    switched M w=Sensor.translate (probe M w true) (offset M-↑(trial M)) := by
  funext i
  have g := transported M w (trial M) (i+(offset M-↑(trial M)))
  rw [show i+(offset M-↑(trial M))+↑(trial M)-offset M=i by omega] at g
  rw [switched,Sensor.translate,probe,change,if_pos rfl,g,home,site]
  split <;> split <;> first | rfl | omega

theorem reversed (h : fits M w) :
    Landing.Boundary (switched M w) (final M) (cost identity+moment false 0) (live w) := by
  have g := Chain.reached (action h true).2
  rw [show (!decide (0<(live w ^^ true).toNat))=live w by cases live w <;> decide] at g
  rw [changed,show offset M-↑(trial M)=
    ↑(cost identity+moment false 0:Nat)-↑(after+9717+10:Nat)-Dock.port (final M) by
      unfold offset Sensor.position
      rw [remaining]
      omega]
  exact g

theorem toggled (h : fits M w) (t : Nat) :
    detector.fires (experiment M w t) ↔ t=alarmDate M ∧ 0<w.count true := by
  rw [experiment]
  split
  · rw [alarm h]
    have l : trial M≤alarmDate M := by
      unfold alarmDate Dock.date HiddenTile.Turn.report
      rw [remaining]
      omega
    omega
  rw [(reversed h).detect (k:=trial M) (by rw [remaining];omega),
    Nat.sub_add_cancel (by omega)]
  simp [live,alarmDate]

theorem common (M : Nat) (w v : List Bool) (i : Int) (l : i+offset M≤ -2) :
    board M w i=board M v i := by
  rw [board,board,Sensor.translate,Sensor.translate,raw,raw,Wall.startFrom,Wall.startFrom,
    if_pos l,if_pos l]

theorem phase (M : Nat) :
    offset M=offset 0-19812800*↑M := by
  have e : final M=final 0+1981280*M := by
    unfold final ready trial moment date delay
    omega
  unfold offset Sensor.position Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center Dock.size
  rw [e]
  omega

theorem periods (i : Int) : western (i-2)=western i ∧ eastern (i+35)=eastern i := by
  constructor
  · rw [western,western,show (i-2)%2=i%2 by omega]
  rw [eastern,eastern,show i+35+offset 0=i+offset 0+35 by omega,Wall.rightPeriod]

theorem backgrounds (h : fits M w) :
    (∀i<Landing.limit (final M) (final M),board M w i=western i) ∧
    (∀i,19+↑(715*(4060*M):Nat)≤i+offset M → board M w i=eastern i) := by
  refine ⟨(reached h).past,fun i l => ?_⟩
  rw [board,Sensor.translate,raw,Wall.rightFrom _ _ (length h) _ (by rw [length h];omega)]
  rw [eastern,Wall.eastern,Wall.eastern,phase,
    show (i+(offset 0-19812800*↑M)-↑(715*0:Nat)+1)%35=
      (i+offset 0-↑(715*0:Nat)+1)%35 by omega]

end Release
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
