import Rule30.PentaTernGate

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

def strip (L : Tape Q) := L.filterMap (fun a => a.map Prod.snd)

def send (p : Program Q) (q : Bool) : Tape Q → Tape Q
  | [] => []
  | a::L => three p q a ++ send p (next p q a) L

omit [DecidableEq Q] in
theorem erase (p : Program Q) (q : Bool) (a : Slot Q) :
    strip (three p q a)=put p q a := by
  have h : (put p q a).length≤3 := by
    cases a with
    | none => exact Nat.zero_le _
    | some v => exact Triad.limit _ _ _
  unfold three child
  generalize put p q a=u at *
  match u with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | _::_::_::_::_ => simp at h

omit [DecidableEq Q] in
theorem extent (p : Program Q) (q : Bool) (L : Tape Q) :
    (send p q L).length=3*L.length := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
    rw [send,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

omit [DecidableEq Q] in
theorem stripAppend (U V : Tape Q) : strip (U++V)=strip U++strip V :=
  List.filterMap_append


omit [DecidableEq Q] in
theorem begin (p : Program Q) (q : Bool) (a : Slot Q) (L : Tape Q) :
    Triad.read p q (strip (a::L))=
      let r := Triad.read p (next p q a) (strip L)
      ⟨r.last,put p q a ++ r.out,alarm p q a || r.high⟩ := by
  cases a with
  | none =>
    simp [strip,next,put,alarm]
  | some a => rfl

omit [DecidableEq Q] in
theorem semantic (p : Program Q) (q : Bool) (L : Tape Q) :
    strip (send p q L)=(Triad.read p q (strip L)).out := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih => rw [send,stripAppend,erase,ih,begin]


end Rule30.Penta.Tern
