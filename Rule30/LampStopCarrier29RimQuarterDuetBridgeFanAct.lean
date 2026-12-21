import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanFlag0
import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanFlag1

/-! At every earlier test the output ray is low. At the
unknown departure, this very ray controls the next complete pair flag.
Inverting the ray once, with all other cells fixed, reverses the flag. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot

open Rearm (West Machine)

def load (b : Bool) (s : RingScan.Tape) := Rearm.prep (plate b) 645 (Rearm.carrier 5 488) s

def flip (z : Row) (n : Nat) (e : Bool) : Row :=
  if e then fun j => if j= -↑(n+62:Nat) then !(z j) else z j else z

def tested (x : Row) (n k : Nat) (e : Bool) := flip (frame x (29*k+43)) n e

theorem verified (b e : Bool) : ∃c,Field.Pair.Prime.parts post
    (lead++Pair.flag (b ^^ e)) c 586 (changed b e)=true := by
  cases b <;> cases e
  · exact ⟨_,step0⟩
  · exact ⟨_,step1⟩
  · exact ⟨_,step2⟩
  exact ⟨_,step3⟩

variable {x : Row} {n k j : Nat} {b : Bool} {s : RingScan.Tape}

theorem loaded (g : West x n=load b s) : Strip x n 645 (plate b) := by
  intro i l
  rw [g,load,Rearm.prep,Rec.concat,if_pos l]

theorem output (l : 2≤n) (a : Arrival x n 0 (29*k))
    (g : Strip x n 645 (plate b)) (h : j≤k) :
    frame x (29*j+43) (-↑(n+62:Nat))=(decide (j=k) && b) := by
  let y := complete x n (Carrier29.start (!b)).testBit
  have A : Agree (West x n) (Carrier29.start (!b)).testBit 65 := by
    intro i z
    exact (g i (by omega)).trans (origin b ⟨i,z⟩)
  have v : ∀i≥(1:Int)-↑(n+65:Nat),x i=y i := localCopy A
  have u : Carrier29.Slot y n (!b) 0 := by
    intro i _
    exact congrFun (completed x n (Carrier29.start (!b)).testBit) i
  have d : Arrival y n 0 (29*j+29*(k-j)) := by
    rw [show 29*j+29*(k-j)=29*k by omega]
    exact Meter.same a (fun i z => (v i (by omega)).symm)
  have f := Fan.compute l u d 2
  have e : ∀c b : Bool,Fan.gate 2 c (!b)=(c && b) := by decide
  rw [e,show decide (k-j=0)=decide (j=k) by rw [decide_eq_decide];omega] at f
  rw [Ruler.same v _ _ (by omega)]
  exact f

theorem raised (l : 2≤n) (h : Shows x n (stage 2)) (g : Strip x n 645 (plate b)) :
    Shows x (n+645) (Rearm.carrier 5 43) ∧
    Strip (frame x 43) (n+59) 586 (state b) ∧
    Shows (frame x 43) (n+59) post := by
  have u := (g.take (show 59≤645 by decide)).piece l h ⟨_,initial b⟩
  have r : Shows x (n+59) pre := by
    unfold pre
    intro i z
    rw [List.getElem_take]
    exact u i (by rw [List.length_take] at z;omega)
  have v : Strip x (n+59) 586 (edge b) := g.drop (show 59≤645 by decide)
  have f := v.visible (by decide) r
  rw [(face b).1] at f
  have q := v.apply r
  rw [show pre.length=43 by decide +kernel] at q
  refine ⟨f,q,?_⟩
  unfold post
  intro i z
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact u _ (by rw [List.length_drop] at z;omega)

theorem edited (u : Strip x (n+59) 586 (state b)) (e : Bool) :
    Strip (flip x n e) (n+59) 586 (changed b e) := by
  intro i h
  cases e
  · simpa [flip,changed] using u i h
  change flip x n true (-↑(n+59+i:Nat))=_
  rw [flip,if_pos rfl,changed,if_pos rfl,show (8:Nat)=2^3 by decide,Nat.testBit_xor,
    Nat.testBit_two_pow]
  have f : x (-↑(n+59+i:Nat))=(state b).testBit i := u i h
  by_cases z : i=3
  · subst i
    rw [if_pos rfl,f,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),f,decide_eq_false (by omega : 3≠i),Bool.xor_false]

theorem unchanged (d : Shows x (n+59) post) (e : Bool) :
    Shows (flip x n e) (n+59) post := by
  have v : ∀i≥(1:Int)-↑(n+59:Nat),flip x n e i=x i := by
    intro i h
    cases e
    · rfl
    rw [flip,if_pos rfl,if_neg (by omega)]
  intro t h
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.same v _ _ (by omega),Ruler.same v _ _ (by omega)]
  exact d _ h

theorem onward (l : 2≤n) (u : Strip x (n+59) 586 (state b)) (d : Shows x (n+59) post)
    (e : Bool) :
    Pair.Signal (flip x n e) (n+645) 48 445 (some (b ^^ e)) := by
  have z := (edited u e).piece (by omega) (unchanged d e) (verified b e)
  change Shows (flip x n e) (n+645) (Rearm.carrier 48 445++Pair.flag (b ^^ e)) at z
  refine ⟨by decide,?_,?_⟩
  · intro r k
    have f := z r (by simp [Rearm.carrier];omega)
    rw [List.getElem_append_left (by simp [Rearm.carrier];omega)] at f
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range] at f
    exact f
  intro i h
  have f := z (445+i) (by simp [Rearm.carrier];rw [Pair.mark] at h;omega)
  rw [List.getElem_append_right (by simp [Rearm.carrier]),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at f
  simp only [Rearm.carrier,List.length_map,List.length_range,Nat.add_sub_cancel_left] at f
  exact f

theorem departure (l : 2≤n) (a : Arrival x n 0 (29*k))
    (h : Shows (frame x (29*k)) n (stage 2)) (g : Strip x n 645 (plate b)) :
    Shows (frame x (29*k)) (n+645) (Rearm.carrier 5 43) ∧
    ∀e,Pair.Signal (tested x n k e) (n+645) 48 445 (some (b ^^ e)) := by
  obtain ⟨f,u,d⟩ := raised l h (g.wait (Strip.cycle (quiet b).1) a (Nat.le_refl k))
  refine ⟨f,fun e => ?_⟩
  rw [tested,Ruler.add]
  exact onward l u d e

end Adjust.Quarter.Duet.Bridge.Rings.Pilot
end Rule30.LampStop.Carrier29.Rim
