import Rule30.ComplexityNCOne

/-!
A layered circuit has a finite bus of arbitrary width. At every layer
any number of gates may share an earlier wire. Expand just the designated
output as a formula. Each binary layer contributes at most one to rank.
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
open Two.Barrington (rank)
variable {m : Nat}

inductive Source (α : Type) where
  | literal (k : α)
  | bit (v : Bool)

inductive Node (m : Nat) where
  | copy (i : Fin m)
  | inv (i : Fin m)
  | meet (i j : Fin m)
  | join (i j : Fin m)

abbrev Layer (m : Nat) := Fin m → Node m
abbrev Bus (m : Nat) := Fin m → Bool

def Source.signal (a : α → Bool) : Source α → Bool
  | .literal k => a k
  | .bit v => v

def Source.term : Source α → Formula α
  | .literal k => .atom k
  | .bit false => .zero
  | .bit true => .neg .zero

def Node.signal (x : Bus m) : Node m → Bool
  | .copy i => x i
  | .inv i => !(x i)
  | .meet i j => x i && x j
  | .join i j => x i || x j

def Node.term (x : Fin m → Formula α) : Node m → Formula α
  | .copy i => x i
  | .inv i => .neg (x i)
  | .meet i j => .both (x i) (x j)
  | .join i j => .neg (.both (.neg (x i)) (.neg (x j)))

def compute (x : Fin m → Source α) (a : α → Bool) : List (Layer m) → Bus m
  | [] => fun j => (x j).signal a
  | u::us => fun j => (u j).signal (compute x a us)

def expand (x : Fin m → Source α) : List (Layer m) → Fin m → Formula α
  | [] => fun j => (x j).term
  | u::us => fun j => (u j).term (expand x us)

theorem expand_correct (x : Fin m → Source α) (a : α → Bool) (us : List (Layer m))
    (j : Fin m) : (expand x us j).eval a = compute x a us j := by
  induction us generalizing j with
  | nil =>
    simp only [expand,compute]
    cases x j with
    | literal => rfl
    | bit v => cases v <;> rfl
  | cons u us ih =>
    simp only [expand,compute]
    cases u j <;> simp [Node.signal,Node.term,Formula.eval,ih]

theorem expand_rank (x : Fin m → Source α) (us : List (Layer m)) (j : Fin m) :
    rank (expand x us j) ≤ us.length := by
  induction us generalizing j with
  | nil =>
    simp only [expand]
    cases x j with
    | literal => exact Nat.le_refl _
    | bit v => cases v <;> exact Nat.le_refl _
  | cons u us ih =>
    simp only [expand,List.length_cons]
    cases u j with
    | copy i | inv i => exact Nat.le.step (ih i)
    | meet i k | join i k => exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih i, ih k⟩)

/-- Every gate may feed many successors. The projected row and clock
depend only on the circuit and the output index. -/
theorem circuit (x : Fin m → Source α) (us : List (Layer m)) (j : Fin m)
    (n c : Nat) (h : 2^us.length ≤ n^c) :
    ∃ t ≤ 78528*n^(2*c), ∃ w : Fin (2*t+1) → Wire α,
    ∀ a, predict t (fun k => (w k).read a) = compute x a us j := by
  let f := expand x us j
  refine ⟨tick f, polynomial f n c ?_, stencil f, ?_⟩
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (expand_rank x us j)) h
  intro a
  rw [projects]
  exact expand_correct _ _ _ _

end Rule30.Complexity.Balanced
