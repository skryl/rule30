import Rule30.DoubleLiveLiftSim

/-!
The same growing word admits the opposite operation with a single
probe. A zero test always reads the first ray. Both operations
can be iterated with no prepared depth or word bound.
-/
namespace Rule30.Two.Lift
open Ladder (Field P beat combine)

def dec (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :=
  P n + set r (beat x (P n)) (n+1) b

variable {r : Nat → Int} {x : Row} {n : Nat} {b : Bool}

theorem dec_bound (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :
    dec r x n b=P n ∨ dec r x n b=3*P n := by
  have e : P (n+1)=2*P n := by rw [P,P,Nat.pow_succ,Nat.mul_comm]
  rw [dec,set,e]
  split <;> omega

theorem dec_pos (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :
    0<dec r x n b := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)

theorem Stored.decrement (h : Stored r x (n+1) b) (c : Bool) :
    Stored r (beat x (dec r x n c)) n c := by
  have z := set_ok (h.field.after (P n)) (n+1) c
  rw [←combine] at z
  refine ⟨h.field.after _,?_,?_,z.1⟩
  · intro j l
    exact (z.2 j (by omega)).trans ((above h.field l).trans (h.prefix_ones _ (by omega)))
  exact (z.2 n (by omega)).trans (by rw [turn h.field,h.prefix_ones n (by omega)];rfl)

theorem Stored.zero (h : Stored r x n b) : x (r 0)=decide (n≠0) := by
  cases n with
  | zero => exact h.stop
  | succ n => exact h.prefix_ones _ (by omega)

theorem Stored.more (h : Stored r x n b) (m : Nat) :
    ∃ t, m≤t ∧ Stored r (beat x t) (n+m) b := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,by rw [Ladder.beat_zero];exact h⟩
  | succ m ih =>
    obtain ⟨t,l,g⟩ := ih
    exact ⟨t+inc r (beat x t) (n+m) b,by have := inc_pos r (beat x t) (n+m) b;omega,
      by rw [combine,Nat.add_succ];exact g.increment b⟩

theorem Stored.less (h : Stored r x n b) (m : Nat) (a : m≤n) :
    ∃ t, m≤t ∧ Stored r (beat x t) (n-m) b := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,by rw [Ladder.beat_zero];exact h⟩
  | succ m ih =>
    obtain ⟨t,l,g⟩ := ih (by omega)
    rw [show n-m=n-(m+1)+1 by omega] at g
    exact ⟨t+dec r (beat x t) (n-(m+1)) b,
      by have := dec_pos r (beat x t) (n-(m+1)) b;omega,by rw [combine];exact g.decrement b⟩

end Rule30.Two.Lift
