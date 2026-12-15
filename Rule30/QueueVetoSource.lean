import Rule30.CompassSirenGate

/-!
Moving one input bit to a later slot of the same phase causes a
generated mark. The quiet input continues to append forever.
-/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)

def live : Word := [false,false,true,false,false]

def rules (i : Nat) : Word :=
  match i with
  | 0 => [true]
  | 1 => [false]
  | 2 => live
  | _ => []

def p : Target where
  prog := ⟨5,by decide,fun i => rules i.val⟩
  mark := ⟨4,by decide⟩
  width := 5
  expands := by decide
  fits := by
    intro i
    change (rules i.val).length ≤ 5
    cases i.val with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ k => cases k with
        | zero => decide
        | succ k => exact Nat.zero_le _

abbrev Start := initial p.prog
abbrev State := Config p.prog

structure Walk (x : State) (n : Nat) (y : State) : Prop where
  done : after x n=y
  earlier : ∀ i<n, ¬p.marked (after x i)

theorem Walk.join {x y z : State} {n m : Nat}
    (h : Walk x n y) (k : Walk y m z) : Walk x (n+m) z := by
  refine ⟨by rw [Siren.add,h.done,k.done],?_⟩
  intro i a
  by_cases e : i<n
  · exact h.earlier i e
  rw [show i=n+(i-n) by omega,Siren.add,h.done]
  exact k.earlier _ (by omega)

def row (a b c : Bool) : Word := [a,b,c,false,false]
def output (a b c : Bool) : Word :=
  (if a then [true] else [])++(if b then [false] else [])++(if c then live else [])

theorem block (a b c : Bool) (w : Word) :
    Walk (Start (row a b c++w)) 5 (Start (w++output a b c)) := by
  constructor
  · cases a <;> cases b <;> cases c <;>
      simp [after,iterateSource,Start,initial,next,p,row,rules,output,live,List.append_assoc] <;> decide
  intro i h
  have f : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · intro g;exact (by decide : (0:Nat)≠4) (congrArg Fin.val g.1)
  · intro g;cases a <;> exact (by decide : (1:Nat)≠4) (congrArg Fin.val g.1)
  · intro g;cases a <;> cases b <;> exact (by decide : (2:Nat)≠4) (congrArg Fin.val g.1)
  · intro g;cases a <;> cases b <;> cases c <;> exact (by decide : (3:Nat)≠4) (congrArg Fin.val g.1)
  intro g
  cases a <;> cases b <;> cases c <;> exact Bool.false_ne_true (Option.some.inj g.2)

end Rule30.QueueVeto
