import Rule30.ComplexityActions
import Rule30.TwoBarrington

/-!
Fixed-cost generators of the alternating group on five states.
Each block contains fifteen X and five Y instructions. Their individual
delays depend on the incoming label. Their sum does not. The four
words also have the same raw width, including the idle word.
-/
namespace Rule30.Complexity.Balanced
open Actions
open Actions.Gate
open Pulse.Five (Formula)
open Two.Barrington (Cycle target)
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option Elab.async false
variable {α : Type}

inductive Op | idle | A | B | C
  deriving Repr, DecidableEq

open Op

def block : Op → List Gate
  | idle => [X,X,X,X,X,X,X,X,X,X,Y,X,Y,X,Y,X,Y,X,Y,X]
  | A => [X,X,Y,X,X,X,X,Y,X,X,X,Y,Y,X,Y,X,X,X,X,X]
  | B => [X,X,Y,X,X,Y,X,X,X,Y,X,X,Y,X,X,X,X,Y,X,X]
  | C => [Y,X,X,X,Y,X,X,Y,X,X,X,X,Y,X,X,Y,X,X,X,X]

def act (op : Op) (i : Cell) : Cell := match op with
  | idle => i
  | A => [3,1,0,2,4][i.val]!
  | B => [2,1,4,3,0][i.val]!
  | C => [2,3,0,1,4][i.val]!

theorem balance (op : Op) (i : Cell) :
    width (block op)=20440 ∧ pulses (block op) i=1227 ∧
    Actions.run (block op) i=act op i := by
  cases op <;> decide +revert +kernel

def exec : List Op → Cell → Cell
  | [],i => i
  | a::p,i => exec p (act a i)

def word : Cycle → List Op
  | .a => [A,C,B]
  | .ai => [C,A,B,B]
  | .b => [B,C,A,B]
  | .bi => [B,A,C]
  | .c => [A,A,C,B]
  | .ci => [C,B,A]

def relabel (i : Cell) : Cell := [0,1,3,2,4][i.val]!

theorem cycles (q : Cycle) (i : Cell) :
    exec (word q) (relabel i)=relabel (q.turn i) := by
  cases q <;> decide +revert +kernel

theorem short (q : Cycle) : (word q).length≤4 := by cases q <;> decide

inductive Control (α : Type) where
  | fixed
  | test (key : α) (neg : Bool)
  deriving Repr, DecidableEq

def enabled (a : α → Bool) : Control α → Bool
  | .fixed => true
  | .test k b => a k ^^ b

abbrev Slot (α : Type) := Control α × Op
abbrev Script (α : Type) := List (Slot α)

def select (a : α → Bool) (s : Slot α) := if enabled a s.1 then s.2 else idle
def issue (a : α → Bool) (p : Script α) := p.flatMap fun s=>block (select a s)
def eval (a : α → Bool) (p : Script α) := exec (p.map (select a))

theorem cost (a : α → Bool) (p : Script α) (i : Cell) :
    width (issue a p)=20440*p.length ∧ pulses (issue a p) i=1227*p.length ∧
    Actions.run (issue a p) i=eval a p i := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s p ih =>
    obtain ⟨r,t,g⟩ := balance (select a s) i
    obtain ⟨u,v,h⟩ := ih (act (select a s) i)
    rw [issue,List.flatMap_cons]
    change width (block (select a s)++issue a p)=_ ∧
      pulses (block (select a s)++issue a p) i=_ ∧
      Actions.run (block (select a s)++issue a p) i=_
    rw [width_append,pulses_append,run_append,g,r,t,u,v,h,List.length_cons]
    exact ⟨by omega,by omega,rfl⟩

end Rule30.Complexity.Balanced
