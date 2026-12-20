import Rule30.CoarseBinary

/-!
For a rule with a finite word missing from its image, a
projection recognizing that word evolves by the zero rule.
We verify absence by following the four possible boundary pairs
of a hypothetical preimage from east to west.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {f : Rule}

def digits (x : Tape) : Nat → List Bool
  | 0 => []
  | m+1 => x 0 :: digits (fun j => x (j+1)) m

theorem digits_equal (e : Agree m x y) : digits x m=digits y m := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [digits,digits,e 0 (by omega)]
    exact congrArg (List.cons _) (ih fun i h => e (i+1) (by omega))

theorem realize (w : List Bool) : ∃x,digits x w.length=w := by
  induction w with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b w ih =>
    obtain ⟨x,e⟩ := ih
    let y : Tape := fun j => if j=0 then b else x (j-1)
    have t : (fun j => y (j+1))=x := by funext j;simp [y]
    refine ⟨y,?_⟩
    rw [List.length_cons,digits,t,e]
    rfl

def possible (f : Rule) (a b : Bool) : List Bool → Bool
  | [] => true
  | r::w => ((f false b a == r) && possible f b false w) ||
    ((f true b a == r) && possible f b true w)

def appears (f : Rule) (w : List Bool) : Bool :=
  possible f false false w || possible f false true w ||
  possible f true false w || possible f true true w

theorem from_row (f : Rule) (x : Row) (i : Int) (m : Nat) :
    possible f (x (i+1)) (x i) (digits (window (run f x 1) i) m)=true := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have t : (fun j : Nat => window (run f x 1) i (j+1))=
        window (run f x 1) (i-1) := by
      funext j
      unfold window
      congr 1
      omega
    have a : window (run f x 1) i 0=f (x (i-1)) (x i) (x (i+1)) := by
      simp [window,run]
    have q := ih (i-1)
    rw [show i-1+1=i by omega] at q
    rw [digits,t,a,possible]
    cases e : x (i-1) <;> rw [e] at q <;> simp [q]

theorem present (f : Rule) (x : Row) (i : Int) (m : Nat) :
    appears f (digits (window (run f x 1) i) m)=true := by
  have a := from_row f x i m
  cases u : x (i+1) <;> cases v : x i <;> rw [u,v] at a <;> simp [appears,a]

def matchWord (w : List Bool) (x : Tape) : Bool := decide (digits x w.length=w)

theorem absent {w : List Bool} (h : appears f w=false) (x : Row) (i : Int) (t : Nat) :
    matchWord w (window (run f x (t+1)) i)=false := by
  apply decide_eq_false
  intro e
  have a := present f (run f x t) i w.length
  rw [←run_add,e,h] at a
  contradiction

theorem missing {w : List Bool} (lo : 2≤w.length) (hi : w.length≤9) (h : appears f w=false) :
    Binary f := by
  refine ⟨w.length,matchWord w,fun _ _ _ => false,lo,hi,?_,?_,?_⟩
  · intro x y e
    rw [matchWord,matchWord,digits_equal e]
  · obtain ⟨x,e⟩ := realize w
    refine ⟨x,window (run f (fun _ => false) 1) 0,?_⟩
    rw [absent h _ _ 0]
    simp [matchWord,e]
  · intro x i
    change matchWord w (window (run f x w.length) i)=false
    rw [show w.length=w.length-1+1 by omega]
    exact absent h _ _ _

end Rule30.Coarse
