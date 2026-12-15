import Rule30.WatchHeadCanalDuplexVerified

/-! Elementary averaging on finite periodic columns.
The chosen phase is found by a bounded maximum scan. -/
namespace Rule30.Cable.Octet

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let p := peak f n
    if f p<f (n+1) then n+1 else p

theorem peak_le (f : Nat → Nat) (n : Nat) : peak f n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h => rw [peak];split <;> omega

theorem maximal (f : Nat → Nat) (n i : Nat) (l : i≤n) :
    f i≤f (peak f n) := by
  induction n with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ n h =>
    rw [peak]
    split <;> by_cases e : i=n+1 <;> first | subst i;omega | have := h (by omega);omega

variable (f g : Nat → Nat) (n : Nat)

theorem sum_add : total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [total,h];omega

theorem sum_const (c : Nat) : total (fun _ => c) n=n*c := by
  induction n with
  | zero => simp [total]
  | succ n h => rw [total,h,Nat.succ_mul]

theorem sum_le (h : ∀i<n,f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i l => h i (by omega)) (h n (by omega))

theorem shift (k : Nat) (h : ∀i,f (i+n)=f i) :
    total (fun i => f (k+i)) n=total f n := by
  have q (g : Nat → Nat) (m : Nat) :
      total (fun i => g (i+1)) m+g 0=total g m+g m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [total,total];omega
  induction k with
  | zero => simp
  | succ k ih =>
    have t := q (fun i => f (k+i)) n
    rw [ih,h,Nat.add_zero] at t
    simp only [Nat.succ_add,Nat.add_succ] at *
    omega

theorem exchange (F : Nat → Nat → Nat) (m : Nat) :
    total (fun j => total (F j) n) m=total (fun i => total (fun j => F j i) m) n := by
  induction m with
  | zero => simp only [total,sum_const,Nat.mul_zero]
  | succ m ih =>
    simp only [total,ih]
    exact (sum_add _ _ _).symm

end Rule30.Cable.Octet
