import Rule30.GridRevisitVisitThreeCompact

/-!
The period-20 half-line gives the same exact local trigger and the same three-cell causal feedback. The western exterior is unconstrained after loading the register.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Three
open Ruler (frame)

variable {x : Row} {k : Nat}

theorem Aligned.returned (h : Aligned x false k) :
    Aligned (frame x 98304) false (k+1) := by
  rw [show 98304=5+98299 from rfl,Ruler.add]
  exact h.finish.next

theorem Aligned.cycles (h : Aligned x false k) (j : Nat) :
    Aligned (frame x (98304*j)) false (k+j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,Nat.add_zero] using h
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.returned

theorem Aligned.runs (h : Aligned x false k) : Runs x k := by
  intro j
  rw [Ruler.add _ _ 5]
  exact ⟨(h.cycles j).showing,(h.cycles j).finish.showing⟩

theorem Aligned.exact (h : Aligned x false k) (t : Nat) :
    fires (frame x t) ↔ t%98304=0 := by
  constructor
  · intro z
    have q : Flag (Dispatch.strip (8192*k) (start 0+t)) := by
      intro j l
      exact (h.track _ (13+j) (by omega)).symm.trans (z j l)
    have e := only _ _ q
    unfold start at e
    omega
  intro l
  rw [show t=98304*(t/98304) by omega]
  intro j p
  exact ((h.cycles _).cells (13+j) (by omega)).trans (fields _ _ p)

theorem controller (k : Nat) :
    Runs (compact k) k ∧ ∀t,fires (frame (compact k) t) ↔ t%98304=0 :=
  ⟨(prepared k).runs,(prepared k).exact⟩

theorem Aligned.feedback (h : Aligned x false k) (j v : Nat) :
    let y := frame x (98304*j+5)
    let z := frame (write y v) 98299
    Shows y (k+j+1) ∧ Shows (write y v) v ∧ Runs z v ∧
      ∀t,fires (frame z t) ↔ t%98304=0 := by
  dsimp only
  rw [Ruler.add x (98304*j) 5]
  have d := (h.cycles j).finish
  have e := d.edit v
  exact ⟨d.showing,e.showing,e.next.runs,e.next.exact⟩

theorem writable (k j v : Nat) :
    let y := frame (compact k) (98304*j+5)
    let z := frame (write y v) 98299
    Shows y (k+j+1) ∧ Shows (write y v) v ∧ Runs z v ∧
      ∀t,fires (frame z t) ↔ t%98304=0 :=
  (prepared k).feedback j v

end Three

end Rule30.Grid.Revisit.Visit
