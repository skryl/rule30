import Rule30.PentaRailOutput

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

variable {L K : List Slot}

def weave (P : Tape) (data : List Frame) := data.flatMap (layout P)

def commands (P : Tape) (L : List Slot) := weave P (L.map frame)

theorem head (P : Tape) (L : List Slot) (z : Slot) :
    commands P (z::L)=script P z ++ commands P L := by
  rw [commands,List.map_cons,weave,List.flatMap_cons,wiring];rfl

theorem size (P : Tape) (L : List Slot) :
    (commands P L).length=width P*L.length := by
  induction L with
  | nil => simp [commands,weave]
  | cons z L ih =>
    rw [head,List.length_append,span,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def descend (P : Tape) (s : Digit) : List Slot → List Slot
  | [] => []
  | z::L => children P s z ++ descend P (after s z) L

theorem extent (P : Tape) (s : Digit) (L : List Slot) :
    (descend P s L).length=(P.length+3)*L.length := by
  induction L generalizing s with
  | nil => simp [descend]
  | cons z L ih =>
    rw [descend,List.length_append,count,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]



theorem semantics (P : Tape) (s : Digit) (L : List Slot) :
    (⟨eval (commands P L) s,remove (descend P s L)⟩ : Penta.State)=send P s (remove L) := by
  have join (u v : List Slot) : remove (u++v)=remove u++remove v := List.filterMap_append
  induction L generalizing s with
  | nil => rfl
  | cons z L ih =>
    rw [head,descend,join,compose,phase]
    cases z with
    | none =>
      rw [(skip P s).1,(skip P s).2]
      exact ih s
    | some r =>
      rw [(done P s r).1,(done P s r).2]
      exact congrArg (pre (put P s r)) (ih (next s r))

def collect (P : Tape) (x : Row) : Nat → List Frame
  | 0 => []
  | n+1 => output P x ++ collect P (stepBy x (width P)) n

theorem measured (h : Live x (commands P L ++ v) y s) :
    collect P x L.length=(descend P s L).map frame := by
  induction L generalizing s x with
  | nil => rfl
  | cons z L ih =>
    rw [head,List.append_assoc] at h
    rw [List.length_cons,collect,single h,ih (written h),descend,List.map_append]

theorem wires (h : Live x (commands P L ++ v) y s) :
    weave P (collect P x L.length)=commands P (descend P s L) := by
  rw [measured h];rfl


end Rule30.Penta.Rail
