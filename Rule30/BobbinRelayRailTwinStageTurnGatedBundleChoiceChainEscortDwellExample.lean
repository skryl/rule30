import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellLate

/-!
A concrete nonhalting input produces a spurious raw halt pair if the return continues past the line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open Flash (demo)
open GuardRun (guard)

/-- Start the four-label program with X = 2, Y = 1. -/
def rowTwo := source demo 576

theorem demoSupport : Supported demo := supported Flash.exampleCode

theorem numbers : Flash.input 1 0=576 ∧ key demo 576=12 ∧ delay demo 576=1452 ∧
    demo.next 576=2137 ∧ other demo 576=2167 ∧
    ¬demo.done 576 ∧ ¬demo.done 2137 ∧ demo.done 2167 := by
  unfold Machine.done
  decide +kernel

theorem silent : ¬seen rowTwo demo.d := by
  rw [rowTwo,←numbers.1,event demoSupport (prepared demo (Flash.input 1 0)) (Flash.positive (Flash.startState 1 0))]
  intro h
  have y := (Flash.event Flash.tiny.1 Flash.tiny.2 (Flash.prepared demo (Flash.input 1 0))
    (Flash.positive _)).mpr h
  exact Nat.succ_ne_zero _ ((Flash.stops 1 0).mp y)

theorem falseAlarm :
    let p := strike demo.d 576 576
    let u := atSlot demo.d 576 576 1452
    let v := late demo 576 576
    let q := strike demo.d 576 2167
    ¬seen rowTwo demo.d ∧ initial rowTwo demo.d p ∧ tap rowTwo p=true ∧
      listen rowTwo demo.d p u 12 ∧
      Ray (Flow.Paths.join u leave) retreat v ∧ ¬Spine.On 3 v ∧
      scan rowTwo v 12 q ∧ guard rowTwo q=(false,true) := by
  obtain ⟨_,k,t,_,e,a,_,b⟩ := numbers
  have f := prepared demo 576
  obtain ⟨r,g⟩ := beyond (i:=576) demoSupport (by decide : 0<576) (Nat.le_refl _) a
  rw [t] at r
  have x := (find (i:=576) (q:=atSlot demo.d 576 576 1452) (h:=12) demoSupport f a).mpr
    ⟨by rw [t],k.symm⟩
  have y := (target (q:=strike demo.d 576 2167) demoSupport f (Nat.le_refl _) a).mpr (by rw [e])
  rw [k] at y
  have p := (reports f 576).2
  have q := status f 2167
  rw [(Trigger.zero _ _).mpr b] at q
  have on : tap (source demo 576) (strike demo.d 576 576)=true := by
    have v (b : Bool) : ¬b=false → b=true := by cases b <;> simp
    exact v _ (mt p.mp a)
  exact ⟨silent,(first f).mpr rfl,on,x,r,g,y,q⟩

theorem dates :
    distance demo.d 576 1452=369273570960 ∧
    distance demo.d 576 1452+12*beta demo.d=376531170960 ∧
    let p := strike demo.d 576 2167
    p.1=361471521196831665 ∧ (408:Int)+p.1-p.2= -168929252303630340 := by
  decide +kernel

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
