import Rule30.PentaPitchTimes

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}

def scheduled (p : Program Q) (c : Code Q) (v : Token Q) (r : Bool) (k : Nat) :=
  ∃i a,(Triad.emit p r v)[i]?=some a ∧ k=whenAt c r i a

def enabled (p : Program Q) (c : Code Q) (v : Token Q) (k : Nat) :=
  scheduled p c v false k ∨ scheduled p c v true k

theorem exactPulse (c : Code Q) (h : Ready c.size t q x y) (v : Token Q) (b : Bool)
    (k : Nat) (d : scheduled p c v r k) :
    tap x b k=(b && decide (q=r)) := by
  obtain ⟨i,a,l,rfl⟩ := d
  have e : i<(Triad.emit p r v).length := by
    apply Nat.lt_of_not_ge
    intro g
    rw [List.getElem?_eq_none g] at l
    contradiction
  have := Triad.limit p r v
  exact tag (admit h b) _ _ (bounded _ _ (by omega) _) (aligned ..)

theorem sends (c : Code Q) (h : Ready c.size t q x y) (v : Token Q) (b : Bool)
    (k : Nat) :
    enabled p c v k ∧ tap x b k=true ↔ b=true ∧ scheduled p c v q k := by
  constructor
  · rintro ⟨l|l,e⟩ <;> rw [exactPulse c h v b k l,Bool.and_eq_true,
      decide_eq_true_eq] at e
    · exact ⟨e.1,e.2.symm ▸ l⟩
    exact ⟨e.1,e.2.symm ▸ l⟩
  rintro ⟨rfl,l⟩
  refine ⟨?_,by rw [exactPulse c h v true k l];simp⟩
  cases q
  · exact Or.inl l
  exact Or.inr l


end Rule30.Penta.Pitch
