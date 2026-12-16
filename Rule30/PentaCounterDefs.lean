import Rule30.PentaModel
import Rule30.TwoMachine

/-! A counter has two symmetric copies of a word separated by three
markers. Growth replaces each letter independently. The inverse scan
reads each image from state zero and returns to state zero, except for
the initial single L that represents zero. -/
namespace Rule30.Penta.Counter
set_option Elab.async false

inductive Letter where
  | L | R | U | V
  deriving DecidableEq, Repr

open Letter

def sigma : Letter → List Letter
  | .L => [U]
  | .R => [L,U,R]
  | .U => [V]
  | .V => [L,V,R]

def expand (back : Bool) (d : Letter) :=
  if back then (sigma d).reverse else sigma d

def numeral (back : Bool) : Nat → List Letter
  | 0 => [L]
  | n+1 => (numeral back n).flatMap (expand back)

theorem mirror (n : Nat) : numeral true n = (numeral false n).reverse := by
  have h (w : List Letter) :
      w.reverse.flatMap (expand true) = (w.flatMap (expand false)).reverse := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      rw [List.reverse_cons,List.flatMap_append,ih,List.flatMap_singleton,List.flatMap_cons,
        List.reverse_append]
      rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,numeral,ih,h]

inductive Cell where
  | value (back : Bool) (d : Letter)
  | left | mid | right
  deriving DecidableEq, Repr

/- A false register index means X. A true one means Y. -/
inductive Symbol (Q : Type) where
  | current (pc : Q) (reg : Bool) (c : Cell)
  | pending (pc : Q) (reg : Bool) (c : Cell)
  | answer (pc : Q) (zero : Bool)
  deriving DecidableEq, Repr

variable {Q : Type}
abbrev Program (Q : Type) := Q → Two.Instr Q
abbrev Tape (Q : Type) := List (Symbol Q)
abbrev Label (Q : Type) := Cell → Symbol Q

def run (f : Label Q) (back : Bool) (w : List Letter) : Tape Q :=
  w.map (fun d => f (.value back d))

def wing (f : Label Q) (back : Bool) (n : Nat) :=
  run f back (numeral back n)

def middle (f : Label Q) : Tape Q := [f .left, f .mid, f .right]

def block (f : Label Q) (n : Nat) : Tape Q :=
  wing f false n ++ middle f ++ wing f true n

def input (s : Two.Config Q) : Tape Q :=
  block (.current s.pc false) s.x ++ block (.current s.pc true) s.y

theorem run.append (f : Label Q) (b : Bool) (u v : List Letter) :
    run f b (u++v)=run f b u++run f b v := List.map_append

theorem input_ne (s : Two.Config Q) : input s ≠ [] := by
  simp [input, block, middle]

def letters := [L,R,U,V]
def cells := [Cell.left, .mid, .right] ++
  letters.map (.value false) ++ letters.map (.value true)

def page (i : Q) : Tape Q :=
  cells.map (.current i false) ++ cells.map (.current i true) ++
  cells.map (.pending i false) ++ cells.map (.pending i true) ++
  [.answer i false, .answer i true]

def alphabet (n : Nat) := (List.ofFn (fun i : Fin n => i)).flatMap page

theorem member {n : Nat} (a : Symbol (Fin n)) : a ∈ alphabet n := by
  have hc (c : Cell) : c ∈ cells := by
    cases c with
    | value b d => cases b <;> cases d <;> decide
    | _ => decide
  have hi (i : Fin n) : i ∈ List.ofFn (fun j : Fin n => j) := List.mem_ofFn.mpr ⟨i,rfl⟩
  apply List.mem_flatMap.mpr
  cases a with
  | current i r c =>
    refine ⟨i,hi i,?_⟩
    cases r <;> simp [page,hc]
  | pending i r c =>
    refine ⟨i,hi i,?_⟩
    cases r <;> simp [page,hc]
  | answer i b =>
    refine ⟨i,hi i,?_⟩
    cases b <;> simp [page]

end Rule30.Penta.Counter
