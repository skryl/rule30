import Rule30.TwoReachUnique

/-!
Each split with B candidate midpoints costs at most 4B times the
largest subprogram, instead of paying for a binary tree of OR gates.
-/
namespace Rule30.Two.Reach.Unique
open Paths (Atom Place Move)
open Ray (Label)
variable {m k n : Nat}

private theorem edge_size (a : Place m) (q : Label m) (d : Move) :
    boundedBy (edge a q d) 40 := by
  unfold edge
  dsimp only
  split
  · exact (bit_size _).weaken (by decide)
  exact meet_size (bit_size _) (bit_size _)

private theorem exactStep_size (a b : Place m) : boundedBy (exactStep a b) 280 := by
  apply choose_size (i:=40)
  intro d
  rw [possible]
  split
  · exact edge_size _ _ _
  exact (const_size _ _).weaken (by decide)

private theorem labelStep_size (a : Place m) (q : Label m) : boundedBy (labelStep a q) 190 := by
  intro t
  have f (d : Move) (h : Paths.flag a d=.one) : (edge a q d t).length≤10 := by
    simp only [edge,if_pos h]
    exact bit_size _ _
  have g := f .incX rfl
  have h := f .incY rfl
  have i := f .wait rfl
  have j := edge_size a q .decX t
  have k := edge_size a q .decY t
  have l := edge_size a q .zeroX t
  have r := edge_size a q .zeroY t
  simp only [labelStep,choose,Paths.moves,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil]
  omega

private theorem accepting_size (a : Place m) : boundedBy (accepting a) (400*(m+1)) := by
  have f (q : Label m) := meet_size (labelStep_size a q) (bit_size (Atom.terminal q))
  have g := choose_size (Paths.labels m) f
  rw [Paths.labels,List.length_ofFn,Nat.mul_comm] at g
  exact g

private theorem initial_size (n : Nat) (a : Place m) (z : Option (Place m)) :
    boundedBy (initial n a z) (400*(m+1)) := by
  cases z with
  | none =>
    rw [initial]
    split
    · exact (bit_size _).weaken (by omega)
    exact accepting_size a
  | some b =>
    rw [initial]
    split
    · exact (const_size _ _).weaken (by omega)
    exact (exactStep_size _ _).weaken (by omega)

def budget (m : Nat) : Nat → Nat
  | 0 => 400*(m+1)
  | k+1 => volume m (2^k)*(4*budget m k)

private theorem volume_pos (m i : Nat) : 0<volume m i := by
  unfold volume
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))

private theorem large (m k : Nat) : 400*(m+1)≤budget m k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [budget]
    exact Nat.le_trans (by omega : 400*(m+1)≤4*budget m k)
      (Nat.le_mul_of_pos_left _ (volume_pos _ _))

theorem build_size (a : Place m) (z : Option (Place m)) (v : n≤2^k) :
    boundedBy (build k n a z) (budget m k) := by
  induction k generalizing n a z with
  | zero => exact initial_size n a z
  | succ k ih =>
    rw [build]
    split
    · exact (initial_size _ _ _).weaken (large _ _)
    rw [Nat.pow_succ] at v
    have f (b : Place m) := meet_size
      (ih (n:=n/2) a (some b) (by omega)) (ih (n:=n-n/2) b z (by omega))
    apply (choose_size _ f).weaken
    rw [budget,show 2*budget m k+2*budget m k=4*budget m k by omega]
    apply Nat.mul_le_mul_right
    refine Nat.le_trans (Local.volume_bound _ _ _ _) ?_
    unfold volume
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem length_bound (q : Label m) (h : Nat) :
    boundedBy (program q h) (budget m (Local.rounds h)) :=
  build_size _ _ (Local.cover h)

/-- k is the ceiling binary logarithm of the horizon, with zero for H≤1. -/
theorem closed (m k : Nat) :
    budget m k≤400*(m+1)*(36*(m+1))^k*2^(k*(k-1)) := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    rw [budget]
    have v : 2*(2^k)+1≤3*(2^k) := by have := Nat.two_pow_pos k;omega
    have l : volume m (2^k)≤(m+1)*((3*2^k)*(3*2^k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul v v)
    refine Nat.le_trans (Nat.mul_le_mul l (Nat.mul_le_mul_left 4 ih)) ?_
    have e : k.succ*(k.succ-1)=k*(k-1)+k+k := by
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]
    rw [e,Nat.pow_add 2 (k*(k-1)+k) k,Nat.pow_add 2 (k*(k-1)) k,
      Nat.pow_succ (36*(m+1)),show 36=3*3*4 by rfl]
    exact Nat.le_of_eq (by ac_rfl)

end Rule30.Two.Reach.Unique
