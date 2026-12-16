import Rule30.PentaTernPins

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

variable [DecidableEq α]

theorem clocked (L : List α) (p : Probe α) :
    offset L p<span L p := by
  rw [offset,span]
  have : (front p.state).length≤4 := by cases p.state <;> decide
  omega

theorem arranged (L : List α) (g : Bank α) (a : α) {K : List α}
    (h : a∈K) : whereAt L g a K<width L g K := by
  induction K with
  | nil => contradiction
  | cons b K ih =>
    rw [whereAt,show width L g (b::K)=span L (g b)+width L g K by rfl]
    split
    · rename_i e
      subst b
      have := clocked L (g a)
      omega
    rename_i e
    have := ih ((List.mem_cons.mp h).resolve_left e)
    omega

def checkAt (p : Program Q) (S : List (Label Q)) := offset S (judge p)
def port (p : Program Q) (S : List (Label Q)) (i : Nat) (a : Label Q) :=
  let r := whereAt S (probe p i) a S
  span S (judge p) +
    (if i=0 then r else width S (probe p 0) S +
      (if i=1 then r else width S (probe p 1) S + r))

theorem checkBound (p : Program Q) (S : List (Label Q)) :
    checkAt p S<ticks p S := by
  rw [checkAt,ticks]
  have := clocked S (judge p)
  omega


theorem portBound (h : Covers S) (p : Program Q) (i : Nat) (l : i<3) (a : Label Q) :
    port p S i a<ticks p S := by
  have e := arranged S (probe p i) a (h a)
  have c : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases c with rfl|rfl|rfl <;> simp [port,ticks] <;> omega

theorem lookup (p : Program Q) (S : List (Label Q)) (F : Cord.Film)
    (i : Nat) (l : i<3) (a : Label Q) :
    ((harvest p S F)[i]?.getD (fun _ => false)) a=(F (port p S i a)).1 := by
  have c : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases c with rfl|rfl|rfl <;> rfl


end Rule30.Penta.Tern
