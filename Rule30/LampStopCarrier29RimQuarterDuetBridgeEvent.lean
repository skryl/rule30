import Rule30.LampStopCarrier29RimQuarterDuetBridgeForge

/-! Planting the early marker makes the pending instruction act as zero.
Erasing the real marker makes it act as pending. Both changes affect just
the marker's easternmost cell. -/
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
set_option maxRecDepth 1500
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Sentry

variable {x : Row} {n r i : Nat} {b : Bool}

theorem exchange (a : Tap.Working x n r b)
    (v : Tap.cells x n=((true,true),(false,false))) (l : Tap.trial i≤r) :
    let j := Tap.trial i
    let z := frame x (464*j+1)
    let y := flip z n
    let selected := !decide (j<r)
    (firing z n ↔ j=r) ∧ (firing y n ↔ j<r) ∧
    frame y 7 (-↑(n+10:Nat))=selected ∧
    Tap.rest (frame y 7) n=0 ∧
    Tap.rest (frame y 8) n=Tap.pulse selected 0 ∧
    Tap.rest (frame y 8) (n+2)=Tap.input i ∧
    Tap.rest (frame y 9) (n+2)=Tap.pulse selected (Tap.input i) := by
  have e : 2*(4*i+3)=Tap.trial i := by unfold Tap.trial;omega
  have f := Tap.ahead (j:=4*i+3) a (by omega)
  rw [e] at f
  have p := marker f
  obtain ⟨g,w,u⟩ := reversal f
  rw [show decide (0<r-Tap.trial i)=decide (Tap.trial i<r) by rw [decide_eq_decide];omega] at g w
  let y := changed (frame x (464*Tap.trial i)) n
  change y (-↑(n+9:Nat))=decide (Tap.trial i<r) at g
  change y (-↑(n+10:Nat))=(!decide (Tap.trial i<r)) at w
  change ∀j,y (-↑(n+11+j:Nat))=frame (frame x (464*Tap.trial i)) 8 (-↑(n+11+j:Nat)) at u
  have eq (j : Nat) : Tap.atRay y (n+11+j)=
      Tap.atRay (frame x (Tap.dateAt i)) (n+11+j) := by
    rw [Tap.atRay,Tap.atRay,Tap.dateAt,Ruler.add,
      show n+11+j+1=n+11+(j+1) by omega]
    rw [u j,u (j+1)]
  obtain ⟨_,_,t,c⟩ := Tap.ready a v l
  have k : Tap.rest y n=0 := by rw [Tap.rest,eq 0];exact t
  have d := Tap.cascade (x:=y) (n:=n)
    (by rw [g,w];simp) k ((eq 2).trans c)
  rw [w] at d
  dsimp only
  rw [Ruler.add x (464*Tap.trial i) 1,
    show frame (flip (frame (frame x (464*Tap.trial i)) 1) n) 8=frame y 1 from Ruler.add _ 7 1,
    show frame (flip (frame (frame x (464*Tap.trial i)) 1) n) 9=frame y 2 from Ruler.add _ 7 2]
  exact ⟨p.1.trans (by omega),p.2.trans (by omega),w,k,d⟩

theorem both (a : Tap.Working x n r b)
    (v : Tap.cells x n=((true,true),(false,false))) (l : Tap.trial i≤r) :
    let t := 464*Tap.trial i+1
    let y := flip (frame x t) n
    Tap.rest (frame y 8) n≠Tap.rest (frame x (t+8)) n ∧
    Tap.rest (frame y 9) (n+2)≠Tap.rest (frame x (t+9)) (n+2) := by
  have u := Tap.physical a v l
  have g := exchange a v l
  dsimp only
  rw [show 464*Tap.trial i+1+8=Tap.dateAt i+1 by unfold Tap.dateAt;omega,
    show 464*Tap.trial i+1+9=Tap.dateAt i+2 by unfold Tap.dateAt;omega,
    u.2.1,u.2.2.2,g.2.2.2.2.1,g.2.2.2.2.2.2,Tap.input]
  cases Tap.high i <;> cases decide (Tap.trial i<r) <;> decide

end Sentry
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
