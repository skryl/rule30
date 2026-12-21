import Rule30.ComplexityAlternatingAddress

/-!
Factor command lookup into a path determined by the address alone,
finite control, then one input query from the source machine.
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

structure Route where
  steps : List Bool
  mode : Mode
  offset : Nat

def push (b : Bool) (r : Route) : Route := {r with steps := b :: r.steps}

def directions : Nat → Mode → Nat → Route
  | 0, m, k => ⟨[],m,k⟩
  | n+1, m, k =>
    let e := get m
    if k<size n then push false (directions n e.left k)
    else if k<2*size n then push true (directions n e.right (k-size n))
    else if k<3*size n then push false (directions n e.again (k-2*size n))
    else push true (directions n e.last (k-3*size n))

theorem route_length (n : Nat) (m : Mode) (k : Nat) :
    (directions n m k).steps.length=n := by
  induction n generalizing m k with
  | zero => rfl
  | succ n ih =>
    simp only [directions]
    split <;> (try split) <;> (try split) <;> simp only [push,List.length_cons,ih]

def Route.pick (r : Route) (x : Pin α × Bool) : Pin α :=
  place (direct r.mode x.2) x.1 r.offset

theorem routed (t : Tree α d) (m : Mode) (k : Nat) :
    let r := directions d m k
    t.atCommand m k=r.pick (t.probe r.steps) := by
  induction t generalizing m k with
  | leaf p s => rfl
  | nand l r ih jh =>
    simp only [atCommand,directions]
    split <;> (try split) <;> (try split) <;> first | exact ih _ _ | exact jh _ _

end Tree

namespace Alternating
variable (a : Alternating σ α)

def instruction (n : Nat) (s : σ) (k : Nat) :=
  let r := Tree.directions (4*n) root k
  r.pick (a.lookup n s r.steps)

def wire (n : Nat) (s : σ) (j : Nat) :=
  grid (Tree.size (4*n)) (a.instruction n s) j

theorem agrees (n : Nat) (s : σ) :
    a.instruction n s = (a.tree n s).atCommand root := by
  funext k
  simp only [instruction,Tree.routed]
  rw [locate a n s _ (Nat.le_of_eq (Tree.route_length _ _ _).symm)]

theorem physical (v : α → Bool) (n : Nat) (s : σ) :
    Balanced.predict (clock (Tree.size (4*n))) (fun j => load v (a.wire n s j.val)) =
      a.accepts v n s := by
  simp only [wire,agrees]
  exact a.predicts v n s

end Alternating
end Rule30.Complexity.Uniform
