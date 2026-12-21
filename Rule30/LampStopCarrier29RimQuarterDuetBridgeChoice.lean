import Rule30.LampStopCarrier29RimQuarterDuetBridgeWitness
import Rule30.LampStopCarrier29RimQuarterDuetBridgeEvent

/-! At the fixed old register a one-bit difference distinguishes every
pending trial from a genuine first hit. At any such trial, planting or
erasing this label by a single diagnostic change reverses both following
operations. All ordinary trials occur on the same unmodified orbit. -/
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
namespace Witness

theorem trialChoice (a : Bank) (w : List Bool) (i : Nat) (l : i≤index w) :
    let x := board a w
    let t := Sentry.date (Tap.trial i)
    let y := Sentry.flip (frame x t) 9719
    let b := decide (i<index w)
    (Sentry.firing (frame x t) 9719 ↔ i=index w) ∧
    frame x (t+7) (-9729)=b ∧
    Tap.rest (frame x (t+8)) 9719=Tap.pulse b 0 ∧
    Tap.rest (frame x (t+9)) 9721=Tap.pulse b (Tap.input i) ∧
    (Sentry.firing y 9719 ↔ i<index w) ∧
    frame y 7 (-9729)=(!b) ∧
    Tap.rest (frame y 7) 9719=0 ∧
    Tap.rest (frame y 8) 9721=Tap.input i ∧
    Tap.rest (frame y 8) 9719≠Tap.rest (frame x (t+8)) 9719 ∧
    Tap.rest (frame y 9) 9721≠Tap.rest (frame x (t+9)) 9721 := by
  have h := mounted (a:=a) (s:=stock a) (launched a w)
  have g : Tap.trial i≤Tap.trial (index w) := by unfold Tap.trial;omega
  have v := h.valid i g
  have e := Sentry.exchange h.working h.initial g
  have f := Sentry.both h.working h.initial g
  dsimp only at v e f ⊢
  have m : (Tap.trial i<Tap.trial (index w)) ↔ i<index w := by unfold Tap.trial;omega
  have n : (Tap.trial i=Tap.trial (index w)) ↔ i=index w := by unfold Tap.trial;omega
  have j : decide (Tap.trial i<Tap.trial (index w))=decide (i<index w) :=
    decide_eq_decide.mpr m
  rw [j] at v e
  have b : base true=6922 := rfl
  have q : Sentry.date (Tap.trial i)=6+(base true+(464*Tap.trial i+1)) := by
    unfold Sentry.date
    omega
  have y : Sentry.date (Tap.trial i)+7=6+(base true+Tap.dateAt i) := by
    unfold Tap.dateAt
    omega
  rw [y,show Sentry.date (Tap.trial i)+8=6+(base true+(Tap.dateAt i+1)) by omega,
    show Sentry.date (Tap.trial i)+9=6+(base true+(Tap.dateAt i+2)) by omega,q]
  rw [show 464*Tap.trial i+1+8=Tap.dateAt i+1 by unfold Tap.dateAt;omega,
    show 464*Tap.trial i+1+9=Tap.dateAt i+2 by unfold Tap.dateAt;omega] at f
  simp only [Ruler.add] at v e f ⊢
  refine ⟨e.1.trans n,v.1,v.2.1,v.2.2.2,e.2.1.trans m,e.2.2.1,e.2.2.2.1,e.2.2.2.2.2.1,?_⟩
  exact f

end Witness
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
