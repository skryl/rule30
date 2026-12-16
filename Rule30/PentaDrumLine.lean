import Rule30.PentaDrumCarry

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

theorem earlier (P : Tape) (B : Board) (n : Nat) (l : n<B.queue.length) :
    (walk P n B).queue[0]?=B.queue[n]? := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    cases e : B.queue with
    | nil => simp [e] at l
    | cons p U =>
      have a : n<U.length := by simpa [e] using l
      have d := extendQueue P B p U e
      rw [walk,ih _ (by rw [d,List.length_append];omega),d,List.getElem?_append_left a]
      rfl

def arrival (P A : Tape) (j i : Nat) := A.length+1 + (P.length+3)*j+i

theorem delivery (P A : Tape) (j i : Nat) (l : i<P.length+3)
    {p : Packet} {U : Train} (e : (walk P j (start A)).queue=p::U) :
    (walk P (arrival P A j i) (start A)).queue[0]?=
      (outgoing P (walk P j (start A)) p)[i]? := by
  have m := depth P A j
  rw [e,List.length_cons,size] at m
  have t : arrival P A j i=j+(U.length+i+1) := by
    rw [arrival,show P.length+3=P.length+2+1 by rfl,Nat.add_mul,Nat.one_mul]
    omega
  have d := extendQueue P _ _ _ e
  rw [t,travel,walk,earlier P _ _ (by rw [d,List.length_append,arity];omega),d,
     List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]


end Rule30.Penta.Drum
