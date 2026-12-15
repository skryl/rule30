import Rule30.TwoReach

/-!
Syntactic pruning before compilation. An impossible displacement yields
a constant-false branch. Remove such branches, padding and double negations
without evaluating even a single atom. This transformation can only reduce
the two depth measures used in the width-five compiler.
-/
namespace Rule30.Two.Reach
open Pulse.Five (Formula)
open Barrington (rank)
open Ray (Table State Label)

variable {α : Type}

private def invert : Formula α → Formula α
  | .neg a => a
  | a => .neg a

private def meet : Formula α → Formula α → Formula α
  | .zero, _ | _, .zero => .zero
  | .neg .zero, b => b
  | a, .neg .zero => a
  | a, b => .both a b

def trim : Formula α → Formula α
  | .zero => .zero
  | .atom x => .atom x
  | .neg a => invert (trim a)
  | .both a b => meet (trim a) (trim b)

private theorem inv_spec (v : α → Bool) (a : Formula α) :
    (invert a).eval v=(!a.eval v) ∧ (invert a).depth≤a.depth+1 ∧
      rank (invert a)≤rank a := by
  unfold invert
  split <;> simp [Formula.eval,Formula.depth,rank] <;> omega

private theorem meet_spec (v : α → Bool) (a b : Formula α) :
    (meet a b).eval v=(a.eval v && b.eval v) ∧
      (meet a b).depth≤max a.depth b.depth+1 ∧
      rank (meet a b)≤max (rank a) (rank b)+1 := by
  unfold meet
  split <;> simp [Formula.eval,Formula.depth,rank] <;> omega

theorem trim_spec (v : α → Bool) (a : Formula α) :
    (trim a).eval v=a.eval v ∧ (trim a).depth≤a.depth ∧ rank (trim a)≤rank a := by
  induction a with
  | zero | atom => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | neg a ih =>
    rw [trim,Formula.eval,Formula.depth,rank]
    obtain ⟨e,d,k⟩ := inv_spec v (trim a)
    rw [e,ih.1]
    exact ⟨rfl,by omega,by omega⟩
  | both a b ih jh =>
    rw [trim,Formula.eval,Formula.depth,rank]
    obtain ⟨e,d,k⟩ := meet_spec v (trim a) (trim b)
    rw [e,ih.1,jh.1]
    exact ⟨rfl,by omega,by omega⟩

variable {m : Nat}

theorem trim_correct (p : Table m) (s : State m) (h : Nat) :
    Formula.eval (Paths.read p s.x s.y) (trim (formula s.pc h))=true ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [(trim_spec _ _).1,correct]

theorem trim_size (q : Label m) (h : Nat) :
    (trim (formula q h)).depth≤bound m h ∧ rank (trim (formula q h))≤rankBound m h := by
  obtain ⟨_,d,k⟩ := trim_spec (fun _ => false) (formula q h)
  exact ⟨Nat.le_trans d (size q h),Nat.le_trans k (rank_size q h)⟩

end Rule30.Two.Reach
