import Rule30.PentaTernDates

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

theorem stage (h : Covers S) (g : Wired p S s₀ f) (k : Nat) :
    ∃q, ∃L : Tape Q, L.length=count s₀ k ∧ Ready (f (date s₀ k)).1 (phase q) ∧
      slide f (date s₀ k) L.length=L.map bit ∧
      ∀t,Triad.output p s₀ (k+t)=Triad.trace p q (strip L) t := by
  induction k with
  | zero =>
    refine ⟨false,start s₀,rfl,?_,g.initial,?_⟩
    · rw [date,g.row]
      exact Cord.mounted [] []
    intro t
    rw [first,Nat.zero_add]
    rfl
  | succ k ih =>
    obtain ⟨q,L,l,r,d,e⟩ := ih
    obtain ⟨u,v,_⟩ := batch h g d r
    rw [l,reach] at u
    refine ⟨(Triad.read p q (strip L)).last,send p q L,?_,u,v,?_⟩
    · rw [extent,l,count]
    intro t
    rw [show k.succ+t=k+(t+1) by omega,e,Triad.trace,semantic]

theorem trace (h : Covers S) (g : Wired p S s₀ f) (k : Nat) :
    Heard p S f (date s₀ k) (count s₀ k) ↔ Triad.output p s₀ k=true := by
  obtain ⟨q,L,l,r,d,e⟩ := stage h g k
  have a := e 0
  rw [Nat.add_zero,Triad.trace] at a
  rw [a,←l]
  exact (batch h g d r).2.2


end Rule30.Penta.Tern
