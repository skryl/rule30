import Rule30.LampStopCarrier29RimQuarterDuetBridgeSentry
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWake
import Rule30.LampStopCarrier29RimQuarterDuetBridgePeriod

/-! The one distinguishing cell of the eleven-ray event has causal
consequences. Plant or erase it and the two subsequent arithmetic operations
are exchanged. The old operands themselves stay unchanged. -/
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
namespace Sentry

def flip (x : Row) (n : Nat) : Row := fun i => if i= -↑n then !(x i) else x i
def label (live : Bool) := if live then 1208 else symbol
def later (live : Bool) := ((incoming live).drop 1).take 7
def stream (live edit : Bool) :=
  send (label (live ^^ edit)) (later live)
def changed (x : Row) (n : Nat) := frame (flip (frame x 1) n) 7

variable {x : Row} {n i r : Nat} {live b : Bool} {v : Trace}

theorem bit (x : Row) (n : Nat) (l : Data x n (label live)) :
    Data (flip x n) n (label (!live)) := by
  intro j h
  rw [show label (!live)=label live ^^^ 2^0 by cases live <;> decide,
    flip,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : j=0
  · subst j
    rw [if_pos (by omega),l 0 h,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),l j h,decide_eq_false (by omega : 0≠j),Bool.xor_false]

theorem stamped (a : Tap.Working x n r b) :
    Data (frame x 1) n (label (decide (0<r))) := by
  have g := Tap.front a
  have l : 0<(incoming (decide (0<r))).length := by
    cases decide (0<r) <;> decide
  have w : ∀k,∀h:0<(incoming k).length,
      tick ((incoming k)[0]'h) seed=label k := by decide +kernel
  rw [←w _ l]
  exact Data.next a.data (g 0 l)

theorem marker (a : Tap.Working x n r b) :
    (firing (frame x 1) n ↔ r=0) ∧
    (firing (flip (frame x 1) n) n ↔ 0<r) := by
  have f := stamped a
  have g := bit _ _ f
  cases r with
  | zero =>
    refine ⟨⟨fun _ => rfl,fun _ => f⟩,⟨?_,by omega⟩⟩
    intro e
    exact False.elim ((by decide : (1208:Nat)%2^11≠symbol%2^11) (equal g e))
  | succ r =>
    rw [decide_eq_true (by omega : 0<r+1)] at f g
    refine ⟨⟨?_,by omega⟩,⟨fun _ => by omega,fun _ => g⟩⟩
    intro e
    exact False.elim ((by decide : (1208:Nat)%2^11≠symbol%2^11) (equal f e))

theorem remains (a : Tap.Working x n r b) :
    Shows (frame x 1) n (later (decide (0<r))) := by
  intro j h
  unfold later at h ⊢
  rw [List.getElem_take,List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact Tap.front a (1+j) (by simp [later] at h;omega)

theorem after (h : Shows x n v) : Shows (flip x n) n v := by
  have f : ∀i≥(1:Int)-↑n,flip x n i=x i := fun i l => if_neg (by omega)
  intro j l
  rw [←h _ l,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same f j _ (by omega),Ruler.same f j _ (by omega)]

theorem check (live : Bool) :
    let p := evolve (label (!live)) (later live)
    (later live).length=7 ∧ p.testBit 9=live ∧ p.testBit 10=(!live) ∧
    stream live false=stream live true := by
  revert live
  decide +kernel

theorem reversal (a : Tap.Working x n r b) :
    let y := changed x n
    let live := decide (0<r)
    y (-↑(n+9:Nat))=live ∧ y (-↑(n+10:Nat))=(!live) ∧
    ∀j,y (-↑(n+11+j:Nat))=frame x 8 (-↑(n+11+j:Nat)) := by
  obtain ⟨len,l,g,e⟩ := check (decide (0<r))
  have old := stamped a
  have z := bit _ _ old
  have u := remains a
  have f := Data.run z (after u)
  rw [len] at f
  refine ⟨(f 9 (by decide)).trans l,(f 10 (by decide)).trans g,?_⟩
  have p := traffic z (after u)
  have q := traffic old u
  rw [stream,stream,Bool.xor_false,Bool.xor_true] at e
  rw [←e] at p
  intro j
  have h : Period.Same (flip (frame x 1) n) (frame x 1) (n+11) (j+1) := by
    intro i l
    rw [flip,if_neg (by omega)]
  have t := h.run p q
  rw [length_send,len,←Ruler.add] at t
  exact t j (by omega)

end Sentry
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
