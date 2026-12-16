import Rule30.PentaTernSlot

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

def harvest (p : Program Q) (S : List (Label Q)) (f : Cord.Film) : List (Signals Q) :=
  let u := Cord.skip f (span S (judge p))
  let v := Cord.skip u (width S (probe p 0) S)
  let w := Cord.skip v (width S (probe p 1) S)
  [group p S 0 u,group p S 1 v,group p S 2 w]

def three (p : Program Q) (q : Bool) (a : Slot Q) :=
  [child p q a 0,child p q a 1,child p q a 2]

theorem generated (h : Covers S) (p : Program Q) (a : Slot Q) (q : Bool) :
    harvest p S (symbol (script p S (bit a)) (phase q))=(three p q a).map bit := by
  dsimp only [harvest,script]
  rw [←codeLength S (judge p) (bit a),Cord.shifted,keep h,output h,nextBank h,
    output h,nextBank h,output h]
  rfl

structure Reply (Q : Type) where
  field : Row
  slots : List (Signals Q)
  flag : Bool

/-- Each bit in w comes from the initialization or one previous
output pin. All copies still require external delays. -/
def circuit (p : Program Q) (S : List (Label Q)) (x : Row) (w : Signals Q) : Reply Q :=
  let u := script p S w
  let f := record x u
  ⟨Drum.runBits x u,harvest p S f,(f (offset S (judge p))).1⟩


theorem report (h : Covers S) (p : Program Q) (a : Slot Q) (q : Bool) :
    (symbol (script p S (bit a)) (phase q) (offset S (judge p))).1=alarm p q a := by
  rw [script,measured h,marked]

theorem gate (h : Covers S) (p : Program Q) (a : Slot Q) (r : Ready x (phase q)) :
    let o := circuit p S x (bit a)
    Ready o.field (phase (next p q a)) ∧
      o.slots=(three p q a).map bit ∧ o.flag=alarm p q a := by
  have f := Cord.runPlain r (script p S (bit a))
  rw [phaseStep h] at f
  have e := Cord.agree r (script p S (bit a))
  have g := (congrArg (harvest p S) e).trans (generated h p a q)
  have d := (congrArg (fun y : Cord.Film => (y (offset S (judge p))).1) e).trans
    (report h p a q)
  dsimp only [circuit,Drum.runBits]
  exact ⟨f,g,d⟩


end Rule30.Penta.Tern
