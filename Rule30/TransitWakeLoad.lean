import Rule30.TransitWakeMark

/-!
Loading the carrier-based register. The time of the reference row
can be chosen in any required carrier phase. Its protected prefix
then has any requested contents. This row is a target for a static
compiler, independent of the accumulator and gate program.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Ruler.Tapped.Flow (Bits Digital)
open Arithmetic (Tape)

def phase (x : Row) (s : Nat) : Bits :=
  fun q i => ray x (2*wait (clock i)+(s+4*q)) (address x i)

variable {x y : Row} {s t i : Nat} {j : Int}

theorem Mark.digital (h : Mark x s) (u : Nat) : Digital (phase x u) := by
  intro i q
  have g := h.late i (2*wait (clock i)) (by omega)
  rw [phase,phase,Nat.mul_add,← Nat.add_assoc u,show 4*2^i=clock i by rfl,Carrier.add,g.flip,← Carrier.add]

theorem Mark.actual (h : Mark x s) (u q i : Nat) (lo : wait (clock i)≤u+4*q) :
    phase x u q i=ray x (u+4*q) (address x i) := by
  have f := (h.late i _ lo).double.multiple (span (clock i)+1)
  rw [Nat.mul_right_comm,Nat.mul_comm _ 2] at f
  rw [phase,Nat.add_comm,Carrier.add]
  exact f _ (Int.le_refl _)

theorem wait.mono {i m : Nat} (lo : i≤m) : wait (clock i)≤wait (clock m) := by
  have f : clock i≤clock m := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) lo)
  have g : bound (clock i)≤bound (clock m) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add f f)
  exact Nat.mul_le_mul f (Nat.add_le_add_right (Nat.mul_le_mul_left 28 g) 1)

def choose (x : Row) (s i : Nat) (w : Tape) :=
  Post.decode (phase x s) w i + 2^i*wait (clock i)

def goal (x : Row) (s i : Nat) (w : Tape) :=
  ray x (s+4*choose x s i w)

theorem choose.late (x : Row) (s i : Nat) (w : Tape) :
    wait (clock i)≤s+4*choose x s i w := by
  have h : wait (clock i)≤choose x s i w := Wake.late _ _ _
  omega

theorem Mark.target (h : Mark x s) (u i : Nat) (w : Tape) :
    Rail (goal x u i w) (clock i) (address x i) := h.late _ _ (choose.late ..)

theorem Mark.loaded (h : Mark x s) (u i : Nat) (w : Tape) (k : Nat) (lt : k<i) :
    goal x u i w (address x k)=w k := by
  unfold goal
  have f := h.digital u
  rw [← h.actual _ _ _ (Nat.le_trans (wait.mono (Nat.le_of_lt lt)) (choose.late ..)),
    choose,f.stable lt]
  exact Post.decode.reads f _ _ k lt

theorem Mark.index (h : Mark x s) (g : Rail (ray x t) (clock i) j) : j=address x i := by
  have a := g.later (wait (clock i))
  have b := (h.ready i).2.2.later t
  rw [← Carrier.add] at a b
  rw [Nat.add_comm] at a
  exact a.unique b

theorem Mark.lower {k : Nat} (h : Mark x s) (lt : k<i) : address x k<address x i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases p : k=i
    · subst k;exact h.next i
    exact Int.lt_trans (ih (by omega)) (h.next _)

/-- Arbitrary replacement at and after the protected address
preserves all lower positions and all lower histories. -/
theorem Mark.splice (h : Mark x s) (u i : Nat) (w : Tape) (room : 1<address x i)
    (pre : Agree (address x i-1) y (goal x u i w)) :
    Mark y (s+(u+4*choose x u i w)) ∧
      Rail y (clock i) (address x i) ∧
      (∀ k, k<i → y (address x k)=w k ∧
        ∀ n, ray y n (address x k)=ray (goal x u i w) n (address x k)) := by
  have m := h.after (u+4*choose x u i w)
  refine ⟨⟨fun j l => (pre _ (by omega)).trans (m.left _ l),?_⟩,
    (h.target u i w).load pre,fun k lt => ?_⟩
  · intro g
    exact m.bit ((pre 1 (by omega)).symm.trans g)
  have lt' := h.lower lt
  exact ⟨(pre _ (by omega)).trans (h.loaded _ _ _ _ lt),fun n => pre.after n _ (by omega)⟩

end Rule30.Transit.Wake
