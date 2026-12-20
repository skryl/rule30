import Rule30.BobbinLogicReturnSubstBalanced
import Rule30.BobbinLogicReturnCountdown

/-!
A two-edit writer for the balanced code. A single high is at
residue zero or two, followed by a common spacer. The three
resulting marks depend only on that high. The spacer restores
the entering phases and can leave any common word behind them.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
open Drift (Sends)
open Action (act below)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def write : Tape := [1,4,2,3,2,1,3,1,2,2,0,3,2,0,0,3,1,3,0,1,4,0]
def leave : Tape := [1,4,2,3,2,1,4,1,4,2,0,4,2,0,2,3,1,0,1,1,1,0]

/-- No part of the spacer supplies a mark of either triple. -/
theorem mark (b : Bool) : Sends write (binary [b]) leave (binary (tile b)) := by
  apply Reel.sound
  cases b <;> decide +kernel

def spacer (c : Tape) := Drift.convert leave write c
def cell (w : Word) (c : Tape) := binary w ++ c
def row (c : Tape) (w : Word) := w.flatMap fun b => cell [b] c
def triples (c : Tape) (w : Word) := w.flatMap fun b => cell (tile b) c

theorem row_nil (w : Word) : row [] w=binary w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [row,List.flatMap_cons,←row,ih,cell,List.append_nil]
    simp [binary,expand]

theorem triples_nil (w : Word) : triples [] w=binary (layer w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [triples,List.flatMap_cons,←triples,ih,cell,List.append_nil]
    simp [binary,expand,layer]

theorem one (b : Bool) (c : Tape) :
    Sends write (cell [b] (spacer c)) write (cell (tile b) c) :=
  (mark b).join (Drift.realizes _ _ c rfl)

theorem parallel (c : Tape) (w : Word) :
    Sends write (row (spacer c) w) write (triples c w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih => exact (one i c).join ih

theorem encode (w : Word) :
    Sends write (row (spacer []) w) write (binary (layer w)) := by
  rw [←triples_nil]
  exact parallel _ _

/-- For fixed entrance and exit histories, inserting a block
between the same two flanks can only insert another block.
In particular an optional high cannot write two different
equal-size outputs under these constraints. -/
theorem insertion {p q l r a x y : Tape}
    (f : Sends p (l++r) q x) (g : Sends p (l++a++r) q y) :
    ∃u v z : Tape,x=u++v ∧ y=u++z++v := by
  have e := g.1.trans f.1.symm
  rw [Action.append,Action.append l r] at e
  have h := Stack.Countdown.cancel e
  refine ⟨below l p,below r (act l p),below a (act l p),?_,?_⟩
  · rw [←f.2,Action.below.product]
  rw [←g.2,Action.below.product,h,Action.below.product]

theorem one_edit {p q l r a x y : Tape}
    (f : Sends p (l++r) q x) (g : Sends p (l++a++r) q y)
    (e : x.length=y.length) : x=y := by
  obtain ⟨u,v,z,rfl,rfl⟩ := insertion f g
  simp only [List.length_append] at e
  rw [List.eq_nil_of_length_eq_zero (show z.length=0 by omega),List.append_nil]

theorem not_optional {p q l r a : Tape} (b : Bool)
    (f : Sends p (l++r) q (binary (tile b)))
    (g : Sends p (l++a++r) q (binary (tile (!b)))) : False := by
  have h := one_edit f g (by cases b <;> rfl)
  revert h
  cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
