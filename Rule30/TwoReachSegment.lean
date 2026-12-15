import Rule30.TwoReachGrid

/-!
Repeated squaring by formula composition. Split an exact number of
source steps into a floor half and a ceiling half. The syntax ranges
over all intermediate vertices. No actual instruction table, operand,
configuration trajectory or guessed witness enters the formula.
-/
namespace Rule30.Two.Reach
open Pulse.Five
open Ray (Label Table State)
open Paths (Atom Place read)

variable {m h x y t n k : Nat} {a b : Place m} {s : State m}

def short (n : Nat) (a b : Place m) : Formula (Atom m) :=
  if n=0 then (if a=b then .neg .zero else .zero) else adjacent a b

def segment (h : Nat) : Nat → Nat → Place m → Place m → Formula (Atom m)
  | 0,n,a,b => short n a b
  | k+1,n,a,b =>
    if n≤1 then short n a b else
      someTrue (vertices m h) (fun c =>
        .both (segment h k (n/2) a c) (segment h k (n-n/2) c b))

private theorem split_run (p : Table m) (s : State m) (i j : Nat) :
    iterateSource (step p) s (i+j)=
      iterateSource (step p) (iterateSource (step p) s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,ih];rfl

private theorem short_end (p : Table m) (u : Paths.Realizes a s x y)
    (v : Inside a t) (l : t+n≤h) (r : n≤1) :
    ∃ b ∈ vertices m h, Paths.Realizes b (iterateSource (step p) s n) x y ∧
      Inside b (t+n) ∧ ∀ z, Formula.eval (read p x y) (short n a z)=true ↔ z=b := by
  rcases show n=0 ∨ n=1 by omega with rfl|rfl
  · refine ⟨a,v.member l,u,v,?_⟩
    intro z
    by_cases e : a=z
    · subst z; simp [short,Formula.eval]
    simp [short,Formula.eval,e,Ne.symm e]
  have w := v.move (Paths.chosen p s)
  refine ⟨_,w.member l,u.after p,w,?_⟩
  intro z
  rw [short,if_neg (by decide),adjacent_eval p u]
  exact eq_comm

theorem endpoint (p : Table m) (u : Paths.Realizes a s x y) (v : Inside a t)
    (l : t+n≤h) (r : n≤2^k) :
    ∃ b ∈ vertices m h, Paths.Realizes b (iterateSource (step p) s n) x y ∧
      Inside b (t+n) ∧ ∀ z, Formula.eval (read p x y) (segment h k n a z)=true ↔ z=b := by
  induction k generalizing n s t a with
  | zero => exact short_end p u v l r
  | succ k ih =>
    by_cases e : n≤1
    · simp only [segment,if_pos e]
      exact short_end p u v l e
    rw [Nat.pow_succ] at r
    obtain ⟨c,mc,rc,vc,fc⟩ := ih u v (n:=n/2) (by omega) (by omega)
    obtain ⟨b,mb,rb,vb,fb⟩ := ih rc vc (n:=n-n/2) (by omega) (by omega)
    rw [← split_run,show n/2+(n-n/2)=n by omega] at rb
    rw [show t+n/2+(n-n/2)=t+n by omega] at vb
    refine ⟨b,mb,rb,vb,?_⟩
    intro z
    rw [segment,if_neg e,some_eval]
    constructor
    · rintro ⟨w,_,f⟩
      rw [Formula.eval,Bool.and_eq_true,fc] at f
      rw [f.1] at f
      exact (fb z).mp f.2
    intro g
    exact ⟨c,mc,by rw [Formula.eval,Bool.and_eq_true,fc,fb];exact ⟨rfl,g⟩⟩

end Rule30.Two.Reach
