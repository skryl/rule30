import Rule30.PentaCounterCost
import Rule30.PentaCM

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}

/-- A letter carries the local stage of an instruction. -/
inductive Token (Q : Type) where
  | base (a : Symbol Q)
  | relay (a : Symbol Q)
  | clear (a : Symbol Q)
  deriving DecidableEq, Repr

open Token

abbrev Word (Q : Type) := List (Token Q)

def encoded (w : Counter.Tape Q) := w.map Token.base
def beginAt (s : Two.Config Q) := encoded (Counter.input s)

def alert (p : Program Q) : Token Q → Bool
  | base (current i _ _) => match p i with
    | .halt => true
    | _ => false
  | _ => false

def change : Rule Q → Bool
  | .free .. => false
  | .fixed _ _ a b _ => xor a b

def toggle (p : Program Q) : Token Q → Bool
  | base (current i r c) => change (first i r c (p i))
  | base (answer _ z) | clear (answer _ z) => z
  | _ => false

def relabel (p : Program Q) (z : Bool) : Symbol Q → Symbol Q
  | pending i r c => current (dest i z (p i)) r c
  | a => a


def emit (p : Program Q) (q : Bool) : Token Q → Word Q
  | base (current i r c) =>
    if alert p (base (current i r c)) then [base (current i r c)]
    else encoded ((controller p).output q (current i r c))
  | base a => [relay a]
  | relay a => [clear (relabel p q a)]
  | clear (answer i z) => encoded (middle (current (dest i z (p i)) (target (p i))))
  | clear a => [base a]

theorem limit (p : Program Q) (q : Bool) (a : Token Q) : (emit p q a).length≤3 := by
  cases a with
  | base a =>
    cases a with
    | current i r c =>
      rw [emit]
      split
      · exact Nat.le_of_ble_eq_true rfl
      rw [encoded,List.length_map]
      exact output_length p _ _
    | _ => exact Nat.le_of_ble_eq_true rfl
  | relay => exact Nat.le_of_ble_eq_true rfl
  | clear a => cases a <;> exact Nat.le_of_ble_eq_true rfl

theorem switch (g : Rule Q) (a : Bool) (h : g.ok a=true) :
    xor a (change g)=g.move a := by
  cases g with
  | free => cases a <;> rfl
  | fixed _ _ b c _ => cases a <;> cases b <;> cases c <;> first | rfl | contradiction


end Rule30.Penta.Triad
