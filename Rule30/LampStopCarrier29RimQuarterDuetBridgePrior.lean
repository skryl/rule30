import Rule30.LampStopCarrier29RimQuarterDuetBridgeAppointment
import Rule30.LampStopCarrier29RimQuarterDuetBridgeEpoch

/-! An old call can be delayed through arbitrarily many earlier uses
of the same bank. The installer can choose which visit has a specified
complete suffix. On every visit the working pair and all used western rays
agree with the corresponding stage of the program. -/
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
namespace Appointment
open Rearm (Machine West)
open Reissue (due answer)

variable {x : Row} {n r i j k c : Nat} {d : Bool} {s : RingScan.Tape}
    {a : Bank} {p : Chain.Program}

theorem prior
    (h : Machine x n (code d r) (prepare d (due a p c j) a (Chain.install false p s)))
    (l : due a p c j≤r) (f : due a p c i≤r) :
    let t := moment d (due a p c i)
    let z := frame x t
    let b := decide (due a p c i<r)
    z (-↑(n+9727:Nat))=b ∧
    ∀edit, Partial (frame (change z (n+9717) edit) (Reissue.ticks a p)) (n+span a+Chain.size p)
      (answer a p (b ^^ edit)) s c := by
  have g := phases h
  rw [Sensor.seed,rounds,if_pos (by unfold due Period.roundsAt;omega)] at g
  have u : Tap.Working (frame x (base d)) (n+9717) r (!d) := g
  have w := (seated h l).west
  rw [date,Ruler.add] at w
  have v := (Period.returns u (Reissue.width a p+c) j l).2
  obtain ⟨q,e⟩ := Period.returns u (Reissue.width a p+c) i f
  have b : decide (0<r-Period.roundsAt (Reissue.width a p+c) i)=decide (due a p c i<r) := by
    rw [decide_eq_decide,due]
    omega
  have t := (Tap.bits q false).2
  rw [Bool.xor_false,b] at t
  dsimp only
  rw [moment,date,Ruler.add,Ruler.add]
  refine ⟨t,fun edit => ?_⟩
  have z := drives q.data (Tap.front q) edit
  rw [b] at z
  rw [show n+span a+Chain.size p=n+9717+11+Reissue.width a p by unfold span Reissue.width;omega]
  apply Reissue.localRun (by omega) z
  rw [Bridge.west]
  intro m l'
  exact (e m l').trans ((v m l').symm.trans (congrFun w _))

/-- Every selected earlier visit actually executes. The appointment
specifies the full continuation exactly once. -/
theorem early
    (h : Machine x n (code d r) (prepare d (Epoch.scale a*j) a s))
    (l : Epoch.scale a*j≤r) (f : i<j) :
    let t := Epoch.start d a i+8
    frame x t (-↑(n+9727:Nat))=true ∧
    Arrival (frame x (t+cost a)) (n+span a) 0 (29*code false (Return.tally true a)) := by
  have g := Nat.mul_lt_mul_of_pos_left f (Epoch.phase a)
  rw [←Epoch.conversion] at h l g
  have v := prior (p:=[]) (s:=s) (i:=i) h l
    (by rw [Epoch.conversion];rw [Epoch.conversion] at l g;omega)
  dsimp only at v
  rw [show moment d (due a [] 0 i)=Epoch.start d a i+8 by
      rw [moment,date,Epoch.conversion,Epoch.start,Epoch.cycleTime,Nat.mul_assoc],
    decide_eq_true (by rw [Epoch.conversion];rw [Epoch.conversion] at l g;omega :
      due a [] 0 i<r)] at v
  have w := (v.2 false).live
  rw [Reissue.ticks,Chain.time,Nat.add_zero,answer,Chain.eval,Chain.size,Nat.add_zero] at w
  dsimp only
  rw [Ruler.add x (Epoch.start d a i+8) (cost a)]
  exact ⟨v.1,w⟩

end Appointment
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
