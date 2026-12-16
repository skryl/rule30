import Rule30.PentaTernFilter

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq α] {S : List α} {z : Option α}

structure Probe (α : Type) where
  state : Bool
  allow : α → Bool

def prefixBits (S : List α) (p : Probe α) (w : Bundle α) : Bits :=
  front p.state ++ line call S p.allow w

def code (S : List α) (p : Probe α) (w : Bundle α) : Bits :=
  prefixBits S p w ++ (call false ++ (line call S p.allow w ++ back p.state))

def offset (S : List α) (p : Probe α) :=
  (front p.state).length + 5*(choose S p.allow).length

def span (S : List α) (p : Probe α) :=
  10 + 10*(choose S p.allow).length

theorem length (g : Bool → Bits) (m : ∀b,(g b).length=5)
    (S : List α) (f : α → Bool) (w : Bundle α) :
    (line g S f w).length=5*(choose S f).length := by
  unfold line
  induction choose S f with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons,List.length_append,m,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem startLength (S : List α) (p : Probe α) (w : Bundle α) :
    (prefixBits S p w).length=offset S p := by
  rw [prefixBits,List.length_append,length call (fun _ => rfl)]
  rfl

theorem codeLength (S : List α) (p : Probe α) (w : Bundle α) :
    (code S p w).length=span S p := by
  simp only [code,List.length_append,startLength,length call (fun _ => rfl),offset,span,
    show (call false).length=5 by rfl]
  have a : ∀r,(front r).length+(back r).length=5 := by decide
  have := a p.state
  omega


def answer (p : Probe α) (q : Bool) (z : Option α) :=
  decide (q=p.state) && z.elim false p.allow

theorem keep (all : Covers S) (p : Probe α) (z : Option α) (q : Bool) :
    eval (code S p (bit z)) (phase q)=phase q := by
  simp only [code,prefixBits,compose,value call identity all,identity]
  exact (test _ p.state q).2

theorem measured (all : Covers S) (p : Probe α) (z : Option α) (q : Bool) (u : Bits) :
    (symbol (code S p (bit z)++u) (phase q) (offset S p)).1=answer p q z := by
  rw [code,List.append_assoc,←startLength S p (bit z)]
  have a := congrFun (Cord.shifted (phase q) (prefixBits S p (bit z))
    ((call false ++ (line call S p.allow (bit z) ++ back p.state)) ++ u)) 0
  rw [Cord.skip,Nat.add_zero] at a
  rw [a,prefixBits,compose,value call identity all]
  exact (test _ p.state q).1


end Rule30.Penta.Tern
