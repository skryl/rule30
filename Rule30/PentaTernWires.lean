import Rule30.PentaTernSchedule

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

theorem load (f : Points Q) (j : Nat) (L : Tape Q)
    (h : ∀i (l : i<L.length),(f (j+i)).2=bit L[i]) :
    slide f j L.length=L.map bit := by
  induction L generalizing j with
  | nil => rfl
  | cons a L ih =>
    have h0 := h 0 (by simp)
    rw [Nat.add_zero,List.getElem_cons_zero] at h0
    rw [List.length_cons,slide,List.map_cons,h0]
    have e : ∀i (l : i<L.length),(f (j+1+i)).2=bit L[i] := by
      intro i l
      rw [show j+1+i=j+(i+1) by omega,h _ (by simpa using l),List.getElem_cons_succ]
    rw [ih (j+1) e]

theorem length3 (p : Program Q) (S : List (Label Q)) (f : Points Q) (j : Nat) :
    (out p S f j).slots.length=3 := rfl

omit [DecidableEq Q] in
theorem rebuild (U : List (Signals Q)) (h : U.length=3) :
    [U[0]?.getD (fun _ => false),U[1]?.getD (fun _ => false),U[2]?.getD (fun _ => false)]=U := by
  match U with
  | [_,_,_] => rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h


theorem actual (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) :
    Wired p S s (play p S s) := by
  constructor
  · rw [play,if_pos rfl]
  · apply load
    intro j l
    rw [Nat.zero_add,entry p S s j l]
  · intro j
    rw [play,if_neg (Nat.succ_ne_zero j)]
    dsimp only [Nat.add_sub_cancel,out]
    rfl
  intro j
  have a := carry p S s j 0 (by decide)
  have b := carry p S s j 1 (by decide)
  have c := carry p S s j 2 (by decide)
  rw [Nat.add_zero] at a
  rw [slide,slide,slide,slide,a,b,c]
  exact rebuild _ (length3 _ _ _ _)


end Rule30.Penta.Tern
