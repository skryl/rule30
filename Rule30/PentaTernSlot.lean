import Rule30.PentaTernLabel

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

abbrev Signals (Q : Type) := Bundle (Label Q)

def script (p : Program Q) (S : List (Label Q)) (w : Signals Q) : Bits :=
  code S (judge p) w ++ (
    bank S (probe p 0) S w ++ (
    bank S (probe p 1) S w ++ (
    bank S (probe p 2) S w ++
    line swap S (turn p) w)))

def ticks (p : Program Q) (S : List (Label Q)) :=
  span S (judge p) +
   (width S (probe p 0) S + (width S (probe p 1) S + (width S (probe p 2) S +
    5*(choose S (turn p)).length)))

theorem cadence (p : Program Q) (S : List (Label Q)) (w : Signals Q) :
    (script p S w).length=ticks p S := by
  simp only [script,List.length_append,uniform,codeLength,length swap (fun _ => rfl),ticks]

theorem phaseStep (h : Covers S) (p : Program Q) (q : Bool) (a : Slot Q) :
    eval (script p S (bit a)) (phase q)=phase (next p q a) := by
  simp only [script,compose,keep h,steady h,value swap stay h,flip,next]

def group (p : Program Q) (S : List (Label Q)) (i : Nat) (f : Cord.Film) : Signals Q :=
  fun k => (f (whereAt S (probe p i) k S)).1

theorem output (h : Covers S) (p : Program Q) (a : Slot Q) (q : Bool) (u : Bits) (i : Nat) :
    group p S i (symbol (bank S (probe p i) S (bit a)++u) (phase q))=bit (child p q a i) := by
  funext k
  rw [group,capture h _ _ (h k),selects]


end Rule30.Penta.Tern
