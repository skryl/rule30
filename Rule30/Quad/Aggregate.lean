import Rule30.Quad.Scale

/-!
A separate score for each of the four states. Zero-sum corrections
can be applied before the three-label merge. After the merge the
unused fourth lane absorbs the equal compensating delay required
in each remaining lane.
-/
namespace Rule30.Quad.Poly
open Polynomial (Expr Inputs eval lengths)

/-- Subtract x everywhere, then add 4*x to exactly one lane. -/
def select (i : Q) (u : List Op) :=
  (exchange i (i+1) u ++ exchange i (i+2) u) ++ exchange i (i+3) u

def restore (u : List Op) :=
  (exchange 0 3 u ++ exchange 1 3 u) ++ exchange 2 3 u

def triple (a : Cost) := add (add (charge a) (charge a)) (charge a)

def fee (i : Q) (x : Int) (s : Q) := (if s=i then 4*x else 0) - x
def repay (x : Int) (s : Q) := if s=3 then -(3*x) else x

variable {u : List Op} {a : Cost} {x : Int}

private theorem different : ∀ i : Q, i ≠ i+1 ∧ i ≠ i+2 ∧ i ≠ i+3 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem select_ok (h : Pair u a x) (i : Q) : Block (select i u) (triple a) (fee i x) := by
  obtain ⟨d1,d2,d3⟩ := different i
  have b := ((move h i _ d1).concat (move h i _ d2)).concat (move h i _ d3)
  have e : fee i x =
      fun s => (gain i (i+1) x s + gain i (i+2) x s) + gain i (i+3) x s := by
    funext s
    match i,s with
    | 0,0 | 0,1 | 0,2 | 0,3
    | 1,0 | 1,1 | 1,2 | 1,3
    | 2,0 | 2,1 | 2,2 | 2,3
    | 3,0 | 3,1 | 3,2 | 3,3 => exact by simp +decide [fee,gain] <;> omega
  rw [e]
  exact b

theorem restore_ok (h : Pair u a x) : Block (restore u) (triple a) (repay x) := by
  have b := ((move h 0 3 (by decide)).concat (move h 1 3 (by decide))).concat
    (move h 2 3 (by decide))
  have e : repay x = fun s => (gain 0 3 x s + gain 1 3 x s) + gain 2 3 x s := by
    funext s
    match s with
    | 0 | 1 | 2 | 3 => exact by simp +decide [repay,gain] <;> omega
  rw [e]
  exact b

abbrev Bank := Q → Expr
def sum (f : Q → Int) := f 0+f 1+f 2+f 3
def scores (w : Inputs) (p : Bank) (q : Q) := square (eval w (p q))
def before (w : Inputs) (p : Bank) :=
  ((select 0 (word w (p 0)) ++ select 1 (word w (p 1))) ++
    select 2 (word w (p 2))) ++ select 3 (word w (p 3))

def after (w : Inputs) (p : Bank) :=
  ((restore (word w (p 0)) ++ restore (word w (p 1))) ++
    restore (word w (p 2))) ++ restore (word w (p 3))

def full (n : Nat → Nat) (p : Bank) :=
  add (add (add (triple (budget n (p 0))) (triple (budget n (p 1))))
    (triple (budget n (p 2)))) (triple (budget n (p 3)))

theorem before_ok (w : Inputs) (p : Bank) :
    Block (before w p) (full (lengths w) p) (fun s => 4 * scores w p s - sum (scores w p)) := by
  have z (i : Q) := select_ok (square_ok w (p i)) i
  have b := (((z 0).concat (z 1)).concat (z 2)).concat (z 3)
  have e (f : Q → Int) : (fun s => 4*f s - sum f) =
      fun s => ((fee 0 (f 0) s + fee 1 (f 1) s) + fee 2 (f 2) s) + fee 3 (f 3) s := by
    funext s
    match s with
    | 0 | 1 | 2 | 3 => exact by simp +decide [fee,sum] <;> omega
  rw [e]
  exact b

theorem after_ok (w : Inputs) (p : Bank) :
    Block (after w p) (full (lengths w) p) (repay (sum (scores w p))) := by
  have z (i : Q) := restore_ok (square_ok w (p i))
  have b := (((z 0).concat (z 1)).concat (z 2)).concat (z 3)
  have e (f : Q → Int) : repay (sum f) =
      fun s => ((repay (f 0) s + repay (f 1) s) + repay (f 2) s) + repay (f 3) s := by
    funext s
    unfold repay sum
    split <;> omega
  rw [e]
  exact b

theorem refund (s : Q) (x : Int) : repay x (label s) = x := by
  have ne : label s ≠ 3 := by decide +revert +kernel
  rw [repay,if_neg ne]

end Rule30.Quad.Poly
