import Rule30.PentaPitchSheet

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

abbrev Tape (Q : Type) := List (Option (Token Q))

def shift (p : Program Q) (q : Bool) (u : Option (Token Q)) :=
  xor q (u.elim false (Triad.toggle p))
def alarm (p : Program Q) (q : Bool) (u : Option (Token Q)) :=
  u.elim false (Triad.alert p) && !q

def send (p : Program Q) (c : Code Q) (q : Bool) : Tape Q → Tape Q
  | [] => []
  | a::L => sheet p c q a ++ send p c (shift p q a) L

theorem extent (p : Program Q) (c : Code Q) (q : Bool) (L : Tape Q) :
    (send p c q L).length=width c.size*L.length := by
  induction L generalizing q with
  | nil => rw [send,List.length_nil,Nat.mul_zero]
  | cons a L ih =>
    rw [send,List.length_append,extent1,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem begin (p : Program Q) (q : Bool) (a : Option (Token Q)) (L : Tape Q) :
    Triad.read p q (strip (a::L))=
      let r := Triad.read p (shift p q a) (strip L)
      ⟨r.last,emit p q a ++ r.out,alarm p q a || r.high⟩ := by
  cases a with
  | none => simp [strip,shift,emit,alarm]
  | some a => rfl


theorem semantic (p : Program Q) (c : Code Q) (q : Bool) (L : Tape Q) :
    strip (send p c q L)=(Triad.read p q (strip L)).out := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih => rw [send,stripSum,erase1,ih,begin]


end Rule30.Penta.Pitch
