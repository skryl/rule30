import Rule30.LampStopCarrier29RimQuarterDuetBridgeInput
import Rule30.LampStopCarrier29RimQuarterDuetBridgeReissue

/-! A delayed decision on the original working pair. The installation
chooses a lower bound j on the incoming count r. When that many rounds
have elapsed, the bit deciding whether r exceeds j drives a fresh
instruction bank and leaves an arbitrary exact continuation. The old
register remains operational with r−j rounds. -/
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

def prepare (d : Bool) (j : Nat) (a : Bank) (s : RingScan.Tape) :=
  mount d (Sensor.install false d j (receiver (Return.body (expand a) s)))

variable {x : Row} {n r j : Nat} {d : Bool} {s : RingScan.Tape} {a : Bank}

theorem phases (h : Machine x n (code d r) (prepare d j a s)) :
    Cue (frame x (base d)) (n+9717) r (!d) true (Sensor.seed false j) := by
  exact initialCue (s:=receiver (Return.body (expand a) s)) h

theorem seated (h : Machine x n (code d r) (prepare d j a s)) (l : j≤r) :
    Seat (frame x (date d j)) (n+9717) (r-j) (!d) (Return.body (expand a) s) := by
  have v := contact (s:=receiver (Return.body (expand a) s)) h l
  exact ⟨v.working,v.west⟩

theorem outcome (h : Machine x n (code d r) (prepare d j a s)) (l : j≤r) (edit : Bool) :
    let z := change (frame x (moment d j)) (n+9717) edit
    let b := decide (j<r) ^^ edit
    z (-↑(n+9727:Nat))=b ∧
    Machine (frame z (cost a)) (n+span a) (code false (Return.tally b a)) s := by
  have u := seated h l
  have e := (Tap.bits u.working edit).2
  have f := drives u.working.data (Tap.front u.working) edit
  have w := u.west
  rw [←west _ _ edit] at w
  have g := Reissue.whole (a:=a) (p:=[]) (s:=s) (by omega) f w
  rw [Reissue.ticks,Chain.time,Nat.add_zero,
    show n+9717+11+Reissue.width a []=n+span a by unfold Reissue.width span;rw [Chain.size];omega,
    Reissue.answer,Chain.eval] at g
  have c : decide (0<r-j)=decide (j<r) := by rw [decide_eq_decide];omega
  rw [c] at g e
  dsimp only
  rw [moment,Ruler.add]
  exact ⟨e,g⟩

theorem issued (h : Machine x n (code d r) (prepare d j a s)) (l : j≤r) :
    frame x (moment d j) (-↑(n+9727:Nat))=decide (j<r) ∧
    Machine (frame x (moment d j+cost a)) (n+span a)
      (code false (Return.tally (decide (j<r)) a)) s := by
  have f := outcome h l false
  dsimp only at f
  rw [Bool.xor_false] at f
  rw [Ruler.add]
  exact f

end Appointment
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
