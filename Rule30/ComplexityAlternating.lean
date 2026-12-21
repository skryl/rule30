import Rule30.ComplexityUniform

/-!
An alternating computation tree with direct input queries. One step
uses four NAND levels regardless of the query, control or assignment.
The machine transitions and the final test are input-independent.
-/
namespace Rule30.Complexity.Uniform
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type} {d : Nat}
variable {σ : Type}

namespace Tree

def pad (p : Pin α) : (n : Nat) → Bool → Tree α n
  | 0, s => .leaf p s
  | n+1, s => .nand (pad p n (!s)) (pad p n (!s))

def branch (ex : Bool) (a b : Tree α d) : Tree α (d+2) :=
  if ex then .nand (.nand a a) (.nand b b)
  else .nand (.nand a b) (.nand a b)

def select (p : Pin α) (a b : Tree α d) : Tree α (d+2) :=
  .nand (.nand (pad p d true) a) (.nand (pad p d false) b)

variable (v : α → Bool)

theorem padded (p : Pin α) (n : Nat) (s : Bool) :
    eval v (pad p n s)=(load v p ^^ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [pad,eval,ih]
    cases load v p <;> cases s <;> rfl

theorem combine (ex : Bool) (a b : Tree α d) :
    eval v (branch ex a b) =
    (if ex then (eval v a || eval v b) else (eval v a && eval v b)) := by
  cases ex <;> simp only [branch,Bool.false_eq_true,↓reduceIte,eval] <;>
    cases eval v a <;> cases eval v b <;> rfl

theorem control (p : Pin α) (a b : Tree α d) :
    eval v (select p a b) = (if load v p then eval v b else eval v a) := by
  simp only [select,eval,padded]
  cases load v p <;> cases eval v a <;> cases eval v b <;> rfl

end Tree

structure Alternating (σ α : Type) where
  query : σ → Pin α
  existential : σ → Bool → Bool
  next : σ → Bool → Bool → σ
  finish : σ → Bool

namespace Alternating
variable (a : Alternating σ α) (v : α → Bool)

def accepts : Nat → σ → Bool
  | 0, s => a.finish s
  | n+1, s =>
    let b := load v (a.query s)
    let left := accepts n (a.next s b false)
    let right := accepts n (a.next s b true)
    if a.existential s b then (left || right) else (left && right)

def tree : (n : Nat) → σ → Tree α (4*n)
  | 0, s => .leaf (literal (a.finish s)) false
  | n+1, s =>
    let both := fun b => Tree.branch (a.existential s b)
       (tree n (a.next s b false)) (tree n (a.next s b true))
    Tree.select (a.query s) (both false) (both true)

theorem simulates (n : Nat) (s : σ) : (a.tree n s).eval v = a.accepts v n s := by
  induction n generalizing s with
  | zero => simp [tree,Tree.eval,value,accepts]
  | succ n ih =>
    simp only [tree,Tree.control,Tree.combine,ih,accepts]
    cases load v (a.query s) <;> rfl

theorem predicts (n : Nat) (s : σ) :
    Balanced.predict (clock (Tree.size (4*n))) (fun j => load v ((a.tree n s).wire j.val)) =
      a.accepts v n s := (Tree.physical _ _).trans (a.simulates v n s)

theorem bound (n : Nat) : clock (Tree.size (4*n)) = 12 + 122040*256^n := by
  rw [Tree.ticks,Nat.pow_mul]

end Alternating
end Rule30.Complexity.Uniform
