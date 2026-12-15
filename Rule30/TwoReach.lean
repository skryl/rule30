import Rule30.TwoReachSegment

/-!
An exact bounded two-counter acceptance formula for a width-five
compiler. The same formula applies to every table and input of the
given dimensions. Binary rank and ordinary depth grow logarithmically
in the horizon times logarithmically in the configuration grid size.
-/
namespace Rule30.Two.Reach
open Pulse.Five
open Ray (Label Table State)
open Paths (Atom Place read)
open Barrington (rank)

variable {m : Nat}

def formula (q : Label m) (h : Nat) : Formula (Atom m) :=
  someTrue (vertices m h) (fun b =>
    .both (segment h (h.log2+1) h (Paths.beginAt q) b) (.atom (.terminal b.pc)))

def bound (m h : Nat) := 6+(h.log2+2)*((volume m h).log2+4)
def rankBound (m h : Nat) := 4+(h.log2+2)*((volume m h).log2+2)

theorem correct (p : Table m) (s : State m) (h : Nat) :
    Formula.eval (Paths.read p s.x s.y) (formula s.pc h)=true ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  have u : Paths.Realizes (Paths.beginAt s.pc) s s.x s.y := by
    simp [Paths.Realizes,Paths.beginAt]
  have v : Inside (Paths.beginAt s.pc) 0 := by simp [Inside,Paths.beginAt]
  obtain ⟨b,e,r,_,f⟩ := endpoint (h:=h) (n:=h) p u v (by omega)
    (Nat.le_of_lt Nat.lt_log2_self)
  rw [formula,some_eval,← Paths.by_horizon,stopped,← r.1]
  constructor
  · rintro ⟨z,_,g⟩
    rw [Formula.eval,Bool.and_eq_true,f,Formula.eval,Paths.read,decide_eq_true_eq] at g
    exact g.1 ▸ g.2
  intro g
  exact ⟨b,e,by rw [Formula.eval,Bool.and_eq_true,f,Formula.eval,Paths.read,decide_eq_true_eq]
                exact ⟨rfl,g⟩⟩

private theorem short_depth (n : Nat) (a b : Place m) : (short n a b).depth≤6 := by
  rw [short]
  split
  · split <;> simp [Formula.depth]
  exact adjacent_depth _ _

theorem segment_depth (h k n : Nat) (a b : Place m) :
    (segment h k n a b).depth≤6+k*((volume m h).log2+4) := by
  induction k generalizing a b n with
  | zero => simpa only [segment,Nat.zero_mul,Nat.add_zero] using short_depth n a b
  | succ k ih =>
    rw [segment]
    split
    · exact Nat.le_trans (short_depth _ _ _) (Nat.le_add_right _ _)
    let d := 6+k*((volume m h).log2+4)
    have z (c : Place m) :
        (Formula.both (segment h k (n/2) a c) (segment h k (n-n/2) c b)).depth≤d+1 := by
      rw [Formula.depth]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _ _ _,ih _ _ _⟩)
    have f := some_depth (vertices m h) _ _ z
    rw [count] at f
    rw [Nat.succ_mul]
    unfold d at f
    omega

theorem size (q : Label m) (h : Nat) : (formula q h).depth≤bound m h := by
  let d := 6+(h.log2+1)*((volume m h).log2+4)
  have z (b : Place m) :
      (Formula.both (segment h (h.log2+1) h (Paths.beginAt q) b)
        (.atom (.terminal b.pc))).depth≤d+1 := by
    rw [Formula.depth,Formula.depth,Nat.max_zero]
    exact Nat.succ_le_succ (segment_depth _ _ _ _ _)
  have f := some_depth (vertices m h) _ _ z
  rw [count] at f
  rw [formula,bound,Nat.succ_mul]
  unfold d at f
  omega

private theorem short_rank (n : Nat) (a b : Place m) : rank (short n a b)≤4 := by
  rw [short]
  split
  · split <;> simp [rank]
  exact adjacent_rank _ _

theorem segment_rank (h k n : Nat) (a b : Place m) :
    rank (segment h k n a b)≤4+k*((volume m h).log2+2) := by
  induction k generalizing a b n with
  | zero => simpa only [segment,Nat.zero_mul,Nat.add_zero] using short_rank n a b
  | succ k ih =>
    rw [segment]
    split
    · exact Nat.le_trans (short_rank _ _ _) (Nat.le_add_right _ _)
    let d := 4+k*((volume m h).log2+2)
    have z (c : Place m) :
        rank (Formula.both (segment h k (n/2) a c) (segment h k (n-n/2) c b))≤d+1 := by
      rw [rank]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _ _ _,ih _ _ _⟩)
    have f := some_rank (vertices m h) _ _ z
    rw [count] at f
    rw [Nat.succ_mul]
    unfold d at f
    omega

theorem rank_size (q : Label m) (h : Nat) : rank (formula q h)≤rankBound m h := by
  let d := 4+(h.log2+1)*((volume m h).log2+2)
  have z (b : Place m) :
      rank (Formula.both (segment h (h.log2+1) h (Paths.beginAt q) b)
        (.atom (.terminal b.pc)))≤d+1 := by
    rw [rank,rank,Nat.max_zero]
    exact Nat.succ_le_succ (segment_rank _ _ _ _ _)
  have f := some_rank (vertices m h) _ _ z
  rw [count] at f
  rw [formula,rankBound,Nat.succ_mul]
  unfold d at f
  omega

end Rule30.Two.Reach
