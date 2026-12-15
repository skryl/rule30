import Rule30.CompassQueueFlareRunwayZeroClock

/-! The duration of an all-zero prefix depends only on its length.
Among prefix command rows, the distance still to travel uniquely
determines both the original length and the command index. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Pulse (Word)

def pace : Nat → Nat
  | 0 => 0
  | i+1 => pace i+3*8^i

def ticks (i : Nat) := 2*pace i

def prepend (n : Nat) (w : Word) := List.replicate n false ++ w

theorem plusOne (n : Nat) (w : Word) : prepend (n+1) w=false::prepend n w := by
  rw [prepend,List.replicate_succ,List.cons_append,prepend]

theorem none (w : Word) : prepend 0 w=w := rfl

theorem duration (i : Nat) : skip (3*i) false=3*8^i := by
  rw [skip,Nat.pow_succ,Nat.pow_mul]
  simp [show 2^3=8 by decide]
  omega

theorem status {i n : Nat} (l : i≤n) (w : Word) :
    launch 0 (prepend n w)+pace i=launch (3*i) (prepend (n-i) w) := by
  induction i with
  | zero => simp [pace]
  | succ i ih =>
    rw [pace,←Nat.add_assoc,ih (by omega),←duration,
      show n-i=n-(i+1)+1 by omega,plusOne,pop,show 3*(i+1)=3*i+3 by omega]

theorem rebase (m : Nat) (w : Word) :
    launch 0 (prepend (2*m) w)+pace (2*m)=64^m*launch 0 w := by
  rw [status (Nat.le_refl _) w,Nat.sub_self,none,formula,formula,
    show 3*(2*m)=6*m by omega,Nat.pow_mul,Nat.pow_zero,Nat.one_mul]

theorem budget (m : Nat) : ticks (2*(m+1))=ticks (2*m)+54*64^m := by
  rw [show 2*(m+1)=2*m+1+1 by omega,ticks,pace,pace,Nat.pow_succ,
      Nat.pow_mul,ticks,show 8^2=64 by decide]
  omega

theorem pace_lt (i : Nat) : pace i<8^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pace,Nat.pow_succ]
    omega

theorem longer {i j : Nat} (l : i<j) : pace i<pace j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have b : 0<8^j := Nat.pow_pos (by decide)
    rw [pace]
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with e|rfl
    · have u := ih e
      omega
    omega

theorem later {i j : Nat} (l : i<j) : ticks i<ticks j :=
  Nat.mul_lt_mul_of_pos_left (longer l) (by decide)

theorem unlimited (u : Nat) : ∃ m,u<ticks (2*m) := by
  have h (i : Nat) : i≤ticks i := by
    induction i with
    | zero => omega
    | succ i ih => have q := later (show i<i+1 by omega);omega
  exact ⟨u+1,Nat.lt_of_lt_of_le (by omega) (h _)⟩

theorem gap {n i j : Nat} (l : i<n) (e : j<n) : ticks j<ticks n-ticks i := by
  cases n with
  | zero => omega
  | succ n =>
    have f (k : Nat) (h : k<n+1) : pace k≤pace n := by
      rcases Nat.lt_or_eq_of_le (show k≤n by omega) with g|g
      · exact Nat.le_of_lt (longer g)
      exact Nat.le_of_eq (congrArg pace g)
    have a := f i l
    have b := f j e
    have p := pace_lt n
    unfold ticks
    rw [pace]
    omega

theorem timing {n m i j : Nat} (a : i<n) (b : j<m)
    (e : ticks n-ticks i=ticks m-ticks j) : n=m ∧ i=j := by
  have q : n=m := by
    rcases Nat.lt_trichotomy n m with h|h|h
    · have z := gap b h
      omega
    · exact h
    have z := gap a h
    omega
  subst m
  have l := later a
  have r := later b
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with h|h|h
  · have u := later h
    omega
  · exact h
  have u := later h
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
