import Rule30.LampStopCarrier29FanStream

/-! Every ordinary slot computes the zero test, then writes the cumulative nonzero flag. -/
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

variable {x : Row} {n t p h : Nat} {b : Bool} {u v : List Bool}

theorem previous : ∀b : Bool,∀g : Fin 5,
    (Edit.edge b (156-29*(g.val+1))).testBit 0=true := by
  decide +kernel

theorem written (l : 2≤n) (s : Slot x n b p) (a : Arrival x n p (t+29*h)) :
    frame x (t+156) (-↑(n+230:Nat))=(decide (0<h) || b) := by
  have r := (a.packed (v:=[b]) ⟨s,trivial⟩).1
  by_cases e : h=0
  · subst h
    rw [Ruler.add]
    exact (initial b l a.active r).2
  rw [decide_eq_true (by omega : 0<h),Bool.true_or]
  by_cases d : 156≤29*h
  · have z := quiet (w:=[b]) (t:=t+156) ⟨s,trivial⟩ (fun r g => a.prior r (by omega))
    have f := a.aligned
    have g : Packed (frame x (t+156)) n 156 [b] := period z (by omega)
    exact (g.1 230 (by decide)).trans (Edit.result b).2.2
  have z := Edit.generated l a.active r
  have f := Edit.stages z r (t:=156-29*h) (by omega) 0 (by decide)
  have c := previous b ⟨h-1,by omega⟩
  change (Edit.edge b (156-29*(h-1+1))).testBit 0=true at c
  rw [show h-1+1=h by omega] at c
  rw [show t+156=t+29*h+(156-29*h) by omega,Ruler.add _ (t+29*h)]
  exact f.trans c

theorem before (u : List Bool) (b : Bool) (v : List Bool) :
    Arrival (board true (u++b::v)) (port u) (offset u) (base u+29*u.count true) ∧
    Packed (board true (u++b::v)) (port u) (offset u) (b::v) := by
  obtain ⟨a,c⟩ := (ready true (u++b::v)).release
  have h : Arrival (board true (u++b::v)) 2 23 6 := ⟨by decide,a,c⟩
  have d := h.through (u:=u) (v:=b::v) (by decide) (placed true _)
  rw [cost,←Nat.add_assoc] at d
  exact d

theorem scan (u : List Bool) (b : Bool) (v : List Bool) :
    Gates (board true (u++b::v)) (base u) (port u) (u.count true) b ∧
    frame (board true (u++b::v)) (base u+156) (pin u)=decide (0<(u++[b]).count true) := by
  obtain ⟨a,s,_⟩ := before u b v
  have l : 2≤port u := by unfold port;omega
  refine ⟨outputs l s a,?_⟩
  rw [pin,written l s a]
  cases b <;> simp

theorem onward (a : Arrival x n p (t+29*h)) (l : 2≤n) (s : Slot x n b p) :
    Arrival x (n+715) (p+5) (t+488+29*(h+b.toNat)) := by
  rw [show t+488+29*(h+b.toNat)=t+29*h+charge b by unfold charge;omega]
  exact a.next l s

end Rule30.LampStop.Carrier29.Fan
