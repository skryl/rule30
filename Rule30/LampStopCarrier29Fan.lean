import Rule30.LampStopCarrier29FanCheck

/-! A zero count produces the active truth-table column. Every positive count produces the other. -/
namespace Rule30.LampStop.Carrier29.Fan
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

variable {x : Row} {n t p h : Nat} {b : Bool}

theorem start_band (d : Slot x n b 0) :
    Edit.Band x (n+59) (edge b 0) := by
  intro i l
  rw [edge,Nat.testBit_div_two_pow,show n+59+i=n+(i+59) by omega,d _ (by omega)]
  rfl

theorem history (a : Shows x (n+59) front) (s : Slot x n b 0) (l : t≤50) :
    Edit.Band (frame x t) (n+59) (edge b t) := by
  induction t with
  | zero => rw [Ruler.origin];exact start_band s
  | succ t ih =>
    rw [Ruler.add,edge]
    apply (ih (by omega)).next
    have e : t<front.length := Nat.lt_of_lt_of_le l (by decide)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e

def site (n : Nat) (op : Op) : Int := -↑(n+pos op:Nat)

theorem active (l : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) (op : Op) :
    frame x (age op) (site n op)=gate op true b ∧
    frame x (age op-29) (site n op)=gate op false b := by
  have f := panel l a s (by decide : 59≤715) (entry b)
  have y := bounds op
  have g (k : Nat) (e : k≤50) :
      frame x k (site n op)=(edge b k).testBit (pos op-59) := by
    have v := history f s e (pos op-59) (by omega)
    rw [site,show n+pos op=n+59+(pos op-59) by omega]
    exact v
  rw [g _ (by omega),g _ (by omega)]
  exact ⟨(facts op b).1,(facts op b).2.1⟩

theorem idle (s : Slot x n b p) (a : Arrival x n p (t+29*h)) (op : Op)
    (l : age op≤29*h) : frame x (t+age op) (site n op)=gate op false b := by
  have z := quiet (w:=[b]) (t:=t+age op) ⟨s,trivial⟩ (fun r g => a.prior r (by omega))
  have e := a.aligned
  have g : Packed (frame x (t+age op)) n (age op) [b] := period z (by omega)
  have f := bounds op
  exact (g.1 _ (by omega : pos op<715)).trans (facts op b).2.2

theorem compute (l : 2≤n) (s : Slot x n b p) (a : Arrival x n p (t+29*h)) (op : Op) :
    frame x (t+age op) (site n op)=gate op (decide (h=0)) b := by
  have f := bounds op
  have r := (a.packed (v:=[b]) ⟨s,trivial⟩).1
  have c := active l a.active r op
  by_cases e : h=0
  · subst h
    rw [Ruler.add]
    exact c.1
  rw [decide_eq_false e]
  by_cases g : h=1
  · subst h
    rw [show t+age op=t+29*1+(age op-29) by omega,Ruler.add _ (t+29*1)]
    exact c.2
  exact idle s a op (by omega)

end Rule30.LampStop.Carrier29.Fan
