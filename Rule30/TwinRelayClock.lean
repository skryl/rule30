import Rule30.TwinRelayOrbit

/-! A fixed schedule for the whole run. No input or answer enters the dates. -/
namespace Rule30.Twin.Loop
open RingScan

def span (r : Nat) := 80+24*r

def clock (r : Nat) := if r=0 then 0 else date (span r) r

def tick (k : Nat) := clock (3*k)

theorem room (k : Nat) : address k+75≤span (3*k) := by
  unfold address span;omega

theorem clock_read (x : Tape) (n i : Nat) (h : i<span n) :
    atTime x (clock n) i=passes x n i := by
  cases n with
  | zero => rw [clock,if_pos rfl,run_eq];rfl
  | succ n =>
    rw [clock,if_neg (by omega)]
    exact observe _ _ _ _ (by unfold span;omega) h

theorem clock_step (x : Tape) (n i : Nat) (h : i<span n) :
    clock n<clock (n+1) ∧
    atTime x (clock (n+1)-clock n) i=scan x i := by
  by_cases q : n=0
  · subst n
    have b := Nat.lt_two_pow_self (n:=span 1)
    have a : 2<span 1 := by unfold span;omega
    rw [clock,if_pos rfl,Nat.sub_zero]
    refine ⟨?_,clock_read x 1 i (by unfold span at *;omega)⟩
    rw [clock,if_neg (by omega),date]
    change 0<2^span 1-1
    omega
  rw [clock,clock,if_neg q,if_neg (by omega)]
  exact wait _ _ _ _ _ (by unfold span;omega) (by unfold span;omega) h

theorem increasing (n : Nat) : clock n<clock (n+1) :=
  (clock_step dark n 0 (by unfold span;omega)).1

theorem forward (k : Nat) : tick k<tick (k+1) := by
  have a := increasing (3*k)
  have b := increasing (3*k+1)
  have c := increasing (3*k+2)
  rw [tick,tick,Nat.mul_succ]
  exact Nat.lt_trans (Nat.lt_trans a b) c

theorem three (x : Tape) (n r i : Nat) (a : i<span n) :
    atTime x (clock (n+r)-clock n) i=passes x r i := by
  have t (u : Nat) : clock n≤clock (n+u) := by
    induction u with
    | zero => exact Nat.le_refl _
    | succ u ih => exact Nat.le_trans ih (Nat.le_of_lt (increasing _))
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero,Nat.sub_self,run_eq]
    rfl
  | succ r ih =>
    have l := t r
    have z := increasing (n+r)
    rw [← Nat.add_assoc n r,show clock (n+r+1)-clock n=
      (clock (n+r)-clock n)+(clock (n+r+1)-clock (n+r)) by omega,
      ← following,(clock_step _ _ _ (by unfold span at *;omega)).2,passes]
    exact same_prefix (fun _ h => ih _ h) _ a

theorem restart (x : Tape) (k i : Nat) (h : i<span (3*k)) :
    atTime x (tick (k+1)-tick k) i=passes x 3 i := by
  rw [tick,tick,Nat.mul_succ]
  exact three _ _ _ _ h

theorem prefix_equal {x y : Tape} {n : Nat} (h : ∀ j<n,x j=y j) (r i : Nat) (a : i<n) :
    passes x r i=passes y r i := by
  induction r generalizing i with
  | zero => exact h _ a
  | succ r ih =>
    rw [passes,passes]
    exact same_prefix (fun _ e => ih _ e) _ a

end Rule30.Twin.Loop
