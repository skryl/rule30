import Rule30.LampStopCarrier29RimQuarterDuetBridgeOverride

/-! A moving hit controls the output flag. Editing the distinguishing
cell alone or the later high alone changes the output. Restoring the high
after editing the hit restores the output. Every edited experiment keeps
the original plate, command bank and complete continuation. -/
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

namespace Adjust.Quarter.Duet.Bridge.Mediator
open Rearm (West)

def receiver (s : RingScan.Tape) := Rearm.prep plate 481 lead s
def atLabel (x : Row) (n : Nat) (stamp : Bool) :=
  if stamp then Sentry.flip (frame x 1) n else frame x 1
def reset (x : Row) (n : Nat) (stamp : Bool) := frame (atLabel x n stamp) 7
def atHigh (x : Row) (n : Nat) (stamp force : Bool) :=
  change (reset x n stamp) n force

variable {x : Row} {n r : Nat} {b : Bool} {s : RingScan.Tape} {v : Trace}

theorem ordinary (x : Row) (n : Nat) : atHigh x n false false=frame x 8 :=
  (Ruler.add x 1 7).symm

theorem seen (a : Tap.Working x n r b) (stamp : Bool) :
    Data (atLabel x n stamp) n (Sentry.label (decide (0<r) ^^ stamp)) ∧
    (Sentry.firing (atLabel x n stamp) n ↔ (decide (0<r) ^^ stamp)=false) := by
  obtain ⟨g,h⟩ := Sentry.marker a
  have e := Sentry.stamped a
  cases stamp
  · rw [Bool.xor_false]
    refine ⟨e,g.trans ?_⟩
    simp
  rw [Bool.xor_true]
  refine ⟨Sentry.bit _ _ e,h.trans ?_⟩
  simp

theorem preserved (g : Shows (frame x 1) n v) (stamp : Bool) :
    Shows (atLabel x n stamp) n v := by
  cases stamp
  · exact g
  exact Sentry.after g

theorem suffix (a : Tap.Working x n r b) (stamp : Bool) :
    Shows (reset x n stamp) n ((incoming (decide (0<r))).drop 8) := by
  have g : Shows (frame x 1) n ((incoming (decide (0<r))).drop 1) := by
    intro j l
    rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact Tap.front a (1+j) (by rw [List.length_drop] at l;omega)
  intro j l
  have e := preserved g stamp (7+j) (by rw [List.length_drop] at l ⊢;omega)
  simp only [List.getElem_drop,←Nat.add_assoc] at e
  rw [reset,List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact e

theorem data (a : Tap.Working x n r b) (stamp force : Bool) :
    Data (atHigh x n stamp force) n (altered (entry (decide (0<r)) stamp) force) := by
  have v := Data.run (seen a stamp).1 (preserved (Sentry.remains a) stamp)
  rw [(Sentry.check _).1] at v
  exact current v force

theorem west (a : Tap.Working x n r b) (stamp force : Bool) :
    West (atHigh x n stamp force) (n+11)=West (frame x 8) (n+11) := by
  rw [atHigh,Bridge.west]
  cases stamp
  · rw [reset,atLabel,if_neg (by decide),←Ruler.add]
  funext i
  exact (Sentry.reversal a).2.2 i

theorem signal (a : Tap.Working x n r b) (stamp force : Bool) :
    let z := atHigh x n stamp force
    let live := decide (0<r)
    z (-↑(n+10:Nat))=(live ^^ stamp ^^ force) ∧
    Shows z (n+11) (input live stamp force) := by
  have e := data a stamp force
  refine ⟨(e 10 (by decide)).trans (observed _ _ _),?_⟩
  exact traffic e ((keep _ _ force).shows (suffix a stamp))

theorem transfer (m : 2≤n) (a : Tap.Working x n r b)
    (w : West (frame x 8) (n+11)=receiver s) (stamp force : Bool) :
    let y := atLabel x n stamp
    let z := atHigh x n stamp force
    let live := decide (0<r) ^^ stamp
    (Sentry.firing y n ↔ live=false) ∧
    z (-↑(n+10:Nat))=(live ^^ force) ∧
    Pair.Signal (frame z 356) (n+492) 0 0 (some (live ^^ force)) ∧
    West (frame z 356) (n+492)=s := by
  have e := signal a stamp force
  obtain ⟨u,v⟩ := Rearm.section_run (s:=s) (by omega) e.2
    ((west a stamp force).trans w) (route _ _ _)
  rw [show lead.length=356 by simp [lead,Rearm.carrier]] at u v
  exact ⟨(seen a stamp).2,e.1,⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,v⟩

end Adjust.Quarter.Duet.Bridge.Mediator
end Rule30.LampStop.Carrier29.Rim
