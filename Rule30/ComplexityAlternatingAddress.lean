import Rule30.ComplexityAlternating

/-!
A walk to a single literal of the alternating computation. Each step
reads four routing bits. Query addresses need only be resolved at
the one leaf, never on the way there.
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

def probe : {n : Nat} → Tree α n → List Bool → Pin α × Bool
  | _, .leaf p s, _ => (p,s)
  | _, .nand l r, route =>
    if route.headD false then r.probe route.tail else l.probe route.tail

theorem even_pad (p : Pin α) (n : Nat) (s : Bool) (r : List Bool) :
    (pad p (2*n) s).probe r=(p,s) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,pad,probe,ite_self,pad,probe,ite_self,Bool.not_not,ih]

theorem choose_branch (ex : Bool) (a b : Tree α d) (x y : Bool) (r : List Bool) :
    (branch ex a b).probe (x :: y :: r)=
    (if (if ex then x else y) then b.probe r else a.probe r) := by
  cases ex <;> cases x <;> cases y <;> rfl

end Tree

namespace Alternating
variable (a : Alternating σ α)

def lookup : Nat → σ → List Bool → Pin α × Bool
  | 0, s, _ => (literal (a.finish s),false)
  | n+1, s, b :: descend :: x :: y :: r =>
    if descend then
      lookup n (a.next s b (if a.existential s b then x else y)) r
    else (a.query s,!b)
  | _+1, _, _ => (.z,false)

theorem locate (n : Nat) (s : σ) (r : List Bool) (h : 4*n≤r.length) :
    (a.tree n s).probe r = a.lookup n s r := by
  induction n generalizing r s with
  | zero => rfl
  | succ n ih =>
    rcases r with (_|⟨b,(_|⟨descend,(_|⟨x,(_|⟨y,r⟩)⟩)⟩)⟩) <;>
      simp only [List.length_cons,List.length_nil] at h
    all_goals try omega
    have rem : 4*n≤r.length := by omega
    cases b <;> cases descend <;> simp only [tree,lookup,Tree.select,Tree.probe,
      List.headD_cons,List.tail_cons,Bool.false_eq_true,↓reduceIte,Tree.choose_branch]
    · rw [show Nat.mul 4 n+2=2*(2*n+1) by change 4*n+2=_;omega,Tree.even_pad]
      rfl
    · cases x <;> cases y <;> split <;> exact ih _ _ rem
    · rw [show Nat.mul 4 n+2=2*(2*n+1) by change 4*n+2=_;omega,Tree.even_pad]
      rfl
    · cases x <;> cases y <;> split <;> exact ih _ _ rem

end Alternating
end Rule30.Complexity.Uniform
