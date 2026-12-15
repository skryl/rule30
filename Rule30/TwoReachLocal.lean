import Rule30.TwoReachLocalSegment

/-!
The exact ball intersections reduce the largest cost term in the
binary rank bound from roughly twice the squared logarithm of H to
one squared logarithm. The proof needs only the enclosing square of
side 2i+1 for the first half length i.
-/
namespace Rule30.Two.Reach.Local
open Paths (Atom Place)
open Pulse.Five (Formula)
open Barrington (rank)
open Ray (Label)

variable {m i j k n : Nat} {α β : Type}

private theorem log_limit (a : Place m) (z : Option (Place m)) (v : i≤2^k) :
    (midpoints a i j z).length.log2≤(m+1).log2+2*k+4 := by
  have h : 2*i+1<2^(k+2) := by
    rw [Nat.pow_add]
    have p : 0<2^k := Nat.two_pow_pos _
    omega
  have f := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.lt_log2_self (n:=m+1)) (Nat.mul_lt_mul_of_lt_of_lt h h)
  rw [← Nat.pow_add,← Nat.pow_add] at f
  have g := Nat.lt_of_le_of_lt (volume_bound a i j z) f
  by_cases e : (midpoints a i j z).length=0
  · simp [e]
  have u := (Nat.log2_lt e).mpr g
  omega

private def height (d : Bool) (f : Formula α) := if d then f.depth else rank f
private def extra (d : Bool) : Nat := if d then 3 else 1

private theorem both (d : Bool) (a b : Formula α) :
    height d (.both a b)=max (height d a) (height d b)+1 := by cases d <;> rfl

private theorem tree (d : Bool) (bs : List β) (f : β → Formula α) (v : Nat)
    (u : ∀ b, height d (f b)≤v) :
    height d (someTrue bs f)≤v+bs.length.log2+extra d := by
  cases d
  · exact some_rank _ _ _ u
  exact some_depth _ _ _ u

private theorem next_bound (d : Bool) (a : Place m) (q : Label m) :
    height d (nextLabel a q)≤3+extra d := by
  have l : Paths.moves.length.log2≤2 := by
    change Nat.log2 7≤2
    have g : Nat.log2 7<3 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  have g : height d (nextLabel a q)≤1+Paths.moves.length.log2+extra d := by
    apply tree
    intro b
    cases d <;> exact Nat.le_refl _
  omega

private def limit (d : Bool) (m k : Nat) :=
  (m+1).log2 + 4 + 2*extra d + k*((m+1).log2+k+4+extra d)

private theorem base_bound (d : Bool) (n : Nat) (a : Place m) (z : Option (Place m)) (k : Nat) :
    height d (base n a z)≤limit d m k := by
  have e : 1≤extra d := by cases d <;> decide
  unfold limit
  cases z with
  | none =>
    rw [base]
    split
    · cases d <;> exact Nat.zero_le _
    have g : height d (haltNext a)≤4+extra d+(Paths.labels m).length.log2+extra d := by
      apply tree
      intro q
      rw [both]
      have u := next_bound d a q
      have v : height d (.atom (Atom.terminal q))=0 := by cases d <;> rfl
      rw [v]
      omega
    rw [Paths.labels,List.length_ofFn] at g
    omega
  | some b =>
    rw [base,short]
    split
    · split <;> cases d <;> simp [height,rank,Formula.depth,extra] <;> omega
    cases d
    · exact Nat.le_trans (adjacent_rank _ _) (by omega)
    exact Nat.le_trans (adjacent_depth _ _) (by omega)

private theorem go_bound (d : Bool) (a : Place m) (z : Option (Place m)) (v : n≤2^k) :
    height d (go k n a z)≤limit d m k := by
  induction k generalizing a n z with
  | zero => exact base_bound _ _ _ _ _
  | succ k ih =>
    rw [go]
    split
    · exact base_bound _ _ _ _ _
    rw [Nat.pow_succ] at v
    have g := log_limit (j:=n-n/2) a z (k:=k) (i:=n/2) (by omega)
    have u (b : Place m) :
        height d (.both (go k (n/2) a (some b)) (go k (n-n/2) b z))≤limit d m k+1 := by
      rw [both]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _ _ (by omega),ih _ _ (by omega)⟩)
    have f := tree d (midpoints a (n/2) (n-n/2) z) _ _ u
    refine Nat.le_trans f ?_
    unfold limit
    rw [Nat.succ_mul k]
    have w := Nat.mul_succ k ((m+1).log2+k+4+extra d)
    rw [show (m+1).log2+k.succ+4+extra d=((m+1).log2+k+4+extra d)+1 by omega,w]
    omega

def rankBound (m h : Nat) :=
  (m+1).log2+6+rounds h*((m+1).log2+rounds h+5)

def bound (m h : Nat) :=
  (m+1).log2+10+rounds h*((m+1).log2+rounds h+7)

theorem rank_size (q : Label m) (h : Nat) : rank (formula q h)≤rankBound m h :=
  Nat.le_trans (trim_spec (fun _ => false) _).2.2
    (go_bound false (Paths.beginAt q) none (cover h))

theorem size (q : Label m) (h : Nat) : (formula q h).depth≤bound m h :=
  Nat.le_trans (trim_spec (fun _ => false) _).2.1
    (go_bound true (Paths.beginAt q) none (cover h))

end Rule30.Two.Reach.Local
