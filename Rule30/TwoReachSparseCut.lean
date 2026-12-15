import Rule30.TwoReachSparseAlarm

/-!
A certified exterior radius gives an explicit finite stopping test.
Among P+1 consecutive, geometrically increasing intervals one has no
operand-compatible candidate. Once that gap covers both the exterior
and the back-propagation bound, the whole row equals an earlier prefix
followed by pure rotations. This catches negative answers as well.
-/
namespace Rule30.Two.Reach.Fast.Sparse
open Ray (Table State)
open Feedback.Five.Latch Feedback.Five.Latch.Once
open First.Resident (Exterior enabled reach)

variable {m : Nat} (s : State m)

def spent : Nat → Nat
  | 0 => 0
  | h+1 => spent h+(candidates s h).length

theorem used (h : Nat) :
    spent s (h+1)=((First.through s.pc h).filter (enabled s m s.pc)).length := by
  induction h with
  | zero => rw [spent,spent,First.through,Nat.zero_add];rfl
  | succ h ih =>
    rw [spent,ih,First.through,List.filter_append,List.length_append];rfl

theorem cap (h : Nat) : spent s h≤Pool.choices m^(m+1) := by
  cases h with
  | zero => exact Nat.zero_le _
  | succ h => rw [used];exact First.Resident.batch_bound s h

theorem grows_spent {i j : Nat} (l : i≤j) : spent s i≤spent s j := by
  induction j with
  | zero => have : i=0 := by omega
            rw [this];omega
  | succ j ih =>
    by_cases g : i=j+1
    · rw [g];omega
    have := ih (by omega)
    rw [spent]
    omega

def jump (a : Nat) := a+939+211*turns s a

def index (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => jump s (index r n)

def bound (r : Nat) := index s r (Pool.choices m^(m+1))

theorem indices (r : Nat) {i j : Nat} (l : i≤j) : index s r i≤index s r j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];omega
    have := ih (by omega)
    rw [index,jump]
    omega

theorem gap (r : Nat) :
    ∃ k, r≤k ∧ k≤bound s r ∧ spent s k=spent s (jump s k) := by
  classical
  by_cases e : ∃ k, r≤k ∧ k≤bound s r ∧ spent s k=spent s (jump s k)
  · exact e
  have c (j : Nat) (l : j≤Pool.choices m^(m+1)+1) : j≤spent s (index s r j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have v := ih (by omega)
      have d : spent s (index s r j)≠spent s (index s r (j+1)) :=
        fun f => e ⟨index s r j,indices s r (i:=0) (by omega),
          indices s r (j:=Pool.choices m^(m+1)) (by omega),f⟩
      have a := grows_spent s (indices s r (i:=j) (j:=j+1) (by omega))
      omega
  have := Nat.le_trans (c _ (Nat.le_refl _)) (cap s _)
  omega

variable (p : Table m) {r : Nat}

theorem equal_spend {i j : Nat} (l : i≤j) (g : spent s i=spent s j) :
    seed p s j=seed p s i := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]
    have := grows_spent s (i:=i) (j:=j) (by omega)
    rw [spent] at g
    have y : candidates s j=[] := List.length_eq_zero_iff.mp (by omega)
    rw [empty p s y,ih (by omega) (by omega)]

theorem fixed_cut (e : Exterior (initial p s) r) :
    ∃ k, k≤bound s r ∧ initial p s=seed p s k := by
  obtain ⟨k,l,a,v⟩ := gap s r
  refine ⟨k,a,?_⟩
  funext i
  by_cases b : -19*↑(turns s (jump s k))≤i
  · rw [segment p s _ i b,equal_spend s p (by unfold jump;omega) v]
  have h := early s (jump s k)
  unfold jump at h b
  rw [e i (by omega),seed,if_pos (by omega)]
  symm
  apply Feedback.Five.Dwell.prefix_tail (guide p s k).safe
  change i < -939-211*↑(guide p s k).cost
  rw [duration];omega

end Rule30.Two.Reach.Fast.Sparse
