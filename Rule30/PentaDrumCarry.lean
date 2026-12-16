import Rule30.PentaDrumSource

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

def outgoing (P : Tape) (B : Board) (p : Packet) : Train :=
  (hit P B p []).1.queue

theorem extendQueue (P : Tape) (B : Board) (p : Packet) (U : Train)
    (e : B.queue=p::U) :
    (visit P B).1.queue=U ++ outgoing P B p := by rw [visit,e];rfl

theorem amount (n : Nat) (f : Cord.Film) : (Cord.collect n f).length=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Cord.collect,List.length_cons,ih]

theorem arity (P : Tape) (B : Board) (p : Packet) :
    (outgoing P B p).length=P.length+3 := by
  simp only [outgoing,hit,List.nil_append,Cord.extract,tag,List.length_cons,
    List.length_map,amount]

def size (P A : Tape) (j : Nat) := A.length+1 + (P.length+2)*j

theorem depth (P A : Tape) (j : Nat) :
    (walk P j (start A)).queue.length=size P A j := by
  induction j with
  | zero => simp [walk,start,beginAt,loadSlots,tag,size]
  | succ j ih =>
    rw [travel]
    change (visit P (walk P j (start A))).1.queue.length=_
    cases e : (walk P j (start A)).queue with
    | nil => rw [e,List.length_nil,size] at ih;omega
    | cons p U =>
      rw [e,List.length_cons] at ih
      rw [extendQueue _ _ _ _ e,List.length_append,arity,size,Nat.mul_succ]
      unfold size at ih
      omega


end Rule30.Penta.Drum
