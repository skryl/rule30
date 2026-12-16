import Rule30.PentaTernStretch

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

theorem batch (h : Covers S) (g : Wired p S s₀ f) {j : Nat}
    (d : slide f j L.length=L.map bit) (r : Ready (f j).1 (phase q)) :
    Ready (f (j+L.length)).1 (phase (Triad.read p q (strip L)).last) ∧
    slide f ((start s₀).length+3*j) (send p q L).length=(send p q L).map bit ∧
    (Heard p S f j L.length ↔ (Triad.read p q (strip L)).high=true) := by
  induction L generalizing j q with
  | nil =>
    refine ⟨r,rfl,?_⟩
    simp [Heard,strip,Triad.read]
  | cons a L ih =>
    rw [List.length_cons,slide,List.map_cons,List.cons.injEq] at d
    obtain ⟨e,t,z⟩ := once h g j d.1 r
    obtain ⟨v,w,c⟩ := ih d.2 e
    rw [begin,List.length_cons,send]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [show j+(L.length+1)=j+1+L.length by omega]
      exact v
    · rw [List.length_append,join,List.map_append,
        show (three p q a).length=3 by rfl,t,
        show (start s₀).length+3*j+3=(start s₀).length+3*(j+1) by omega,w]
    rw [heardStep,z,c,Bool.or_eq_true]


end Rule30.Penta.Tern
