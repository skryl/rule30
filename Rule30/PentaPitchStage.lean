import Rule30.PentaPitchDates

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
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

theorem stage (g : Wired p c d s₀ w f) (k : Nat) :
    ∃q, ∃L : Tape Q, L.length=count c s₀ k ∧ Held (f (date c s₀ k)).1 (w.stock (date c s₀ k)) (phase q) ∧
      slide (present c d f) (date c s₀ k) L.length=L ∧
      ∀t,Triad.output p s₀ (k+t)=Triad.trace p q (strip L) t := by
  induction k with
  | zero =>
    refine ⟨false,start c s₀,rfl,g.row,initial g,?_⟩
    intro t
    rw [first,Nat.zero_add]
    rfl
  | succ k ih =>
    obtain ⟨q,L,l,r,d,e⟩ := ih
    obtain ⟨u,v,_⟩ := batch g d r
    rw [l,reach] at u
    refine ⟨(Triad.read p q (strip L)).last,send p c q L,?_,u,v,?_⟩
    · rw [extent,l,count]
    intro t
    rw [show k.succ+t=k+(t+1) by omega,e,Triad.trace,semantic]

theorem trace (g : Wired p c d s₀ w f) (k : Nat) :
    Heard p c d f (date c s₀ k) (count c s₀ k) ↔ Triad.output p s₀ k=true := by
  obtain ⟨q,L,l,r,d,e⟩ := stage g k
  have a := e 0
  rw [Nat.add_zero,Triad.trace] at a
  rw [a,←l]
  exact (batch g d r).2.2

end Rule30.Penta.Pitch
