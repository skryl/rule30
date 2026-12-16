import Rule30.PentaTernLocal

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

def feed (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (x : Row) (j : Nat) : Signals Q :=
  if l : j<(start s).length then bit (start s)[j]
  else fun a =>
    let n := j-(start s).length
    lamp x (ticks p S*(n/3)+port p S (n%3) a)

/-- Specification on the initial row. These are equalities between
cells of the ordinary orbit, even on the delayed connections. -/
structure Mount (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (x : Row) : Prop where
  beginAt : holds x 0 0
  localRule : Returns x
  supply : ∀j i (l : i<(pins p S).length),
    pin x (ticks p S*j+i)=sample (feed p S s x j) (pins p S)[i]

def pulse (p : Program Q) (S : List (Label Q)) (x : Row) (j : Nat) :=
  lamp x (ticks p S*j+checkAt p S)

theorem scheduled (m : Mount p S s₀ x) (j : Nat) :
    Presents x (ticks p S*j) (script p S (feed p S s₀ x j)) := by
  rw [←wiring]
  intro i l
  rw [List.getElem_map]
  exact m.supply j i _


theorem delayed (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (x : Row) (j i : Nat) (l : i<3) (a : Label Q) :
    feed p S s x ((start s).length+3*j+i) a=
      lamp x (ticks p S*j+port p S i a) := by
  let n := (start s).length
  have e : ¬n+3*j+i<n := by omega
  have u : (n+3*j+i-n)/3=j := by omega
  have v : (n+3*j+i-n)%3=i := by omega
  rw [feed,dif_neg e]
  dsimp only
  rw [u,v]

omit [DecidableEq Q] in
theorem after (s : Two.Config Q) (j i : Nat) :
    j<(start s).length+3*j+i := by
  have := nonempty s
  omega

theorem causality (h : Covers S) (p : Program Q) (s : Two.Config Q)
    (j i : Nat) (l : i<3) (a : Label Q) (k : Nat) :
    ticks p S*j+port p S i a<ticks p S*((start s).length+3*j+i)+k := by
  have u := portBound h p i l a
  have v := Nat.mul_le_mul_left (ticks p S) (show j+1≤_ from after s j i)
  rw [Nat.mul_succ] at v
  omega


end Rule30.Penta.Tern
