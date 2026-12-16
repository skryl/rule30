import Rule30.PentaTwinDelay

/-! Set the initial capacity to a power of sixteen. This makes the
required delay a multiple of five, so it shifts reports onto a single
calendar without changing which appendants will run. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
variable {Q : Type} [DecidableEq Q] {p : Program Q}

def capacity (m : Nat) := 4^(2*m)
def warmup (d : Timing p) (m : Nat) := (d.A-10*d.F)*(capacity m-1)

theorem capacity_positive (m : Nat) : 0<capacity m := Nat.pow_pos (by decide)

theorem fits (x y : Nat) : 2^x+2^y+3 ≤ capacity (x+y+1) := by
  have a : 2^x ≤ (2:Nat)^(x+y) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^y ≤ (2:Nat)^(x+y) := Nat.pow_le_pow_right (by decide) (by omega)
  have c : 0<(2:Nat)^(x+y) := Nat.pow_pos (by decide)
  have d : 2^(x+y+3) ≤ (2:Nat)^(2*(2*(x+y+1))) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,Nat.pow_mul] at d
  change 2^(x+y)*8 ≤ capacity (x+y+1) at d
  omega

theorem capacity_mod (m : Nat) : capacity m % 5 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capacity,Nat.mul_succ,Nat.pow_add,←capacity,Nat.mul_mod,ih]

theorem warmup_mod (d : Timing p) (m : Nat) : warmup d m % 5 = 0 := by
  have l := capacity_positive m
  have e := capacity_mod m
  have f : (capacity m-1)%5=0 := by omega
  rw [warmup,Nat.mul_mod,f,Nat.mul_zero,Nat.zero_mod]

theorem date_sum (d : Timing p) {h : Nat} (e : 0<h) (n : Nat) :
    date d h n + 7 + d.A*h = 10*d.F*h + d.A*h*(2*4^n) := by
  have g : 0<(4:Nat)^n := Nat.pow_pos (by decide)
  have k : 7≤d.A*h := by
    have := Nat.mul_le_mul_right h d.positive
    omega
  have r := Nat.mul_le_mul_left (d.A*h) (show 1≤2*4^n-1 by omega)
  rw [Nat.mul_one] at r
  rw [date,Nat.sub_add_cancel (by omega),Nat.add_assoc,←Nat.mul_succ,
    show Nat.succ (2*4^n-1)=2*4^n by omega]

theorem warmup_sum (d : Timing p) (wide : 20*d.F ≤ d.A) (m : Nat) :
    warmup d m + 10*d.F*capacity m + d.A = d.A*capacity m + 10*d.F := by
  have g := capacity_positive m
  have a : warmup d m + 10*d.F*(capacity m-1) = d.A*(capacity m-1) := by
    rw [warmup,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at a
  have b := Nat.mul_le_mul_left (10*d.F) (show 1≤capacity m from g)
  have c := Nat.mul_le_mul_left d.A (show 1≤capacity m from g)
  rw [Nat.mul_one] at b c
  omega

theorem aligned (d : Timing p) (wide : 20*d.F ≤ d.A) (m n : Nat) :
    date d 1 (2*m+n) = warmup d m + date d (capacity m) n := by
  have a := date_sum d (h:=1) (by decide) (2*m+n)
  have b := date_sum d (capacity_positive m) n
  have r := warmup_sum d wide m
  have e : 2*4^(2*m+n)=capacity m*(2*4^n) := by rw [capacity,Nat.pow_add];ac_rfl
  rw [Nat.mul_one,Nat.mul_one,e,←Nat.mul_assoc d.A (capacity m)] at a
  omega

theorem before_start (d : Timing p) (wide : 20*d.F ≤ d.A) {m j : Nat} (e : j<2*m) :
    date d 1 j < warmup d m := by
  have a := date_sum d (h:=1) (by decide) j
  rw [Nat.mul_one,Nat.mul_one] at a
  have b : 2*(2*4^j) ≤ capacity m := by
    rw [←Nat.mul_assoc,show 2*2=4 by rfl,Nat.mul_comm,←Nat.pow_succ,capacity]
    exact Nat.pow_le_pow_right (by decide) e
  have c := Nat.mul_le_mul_left d.A b
  rw [Nat.mul_left_comm d.A 2 (2*4^j)] at c
  have f := Nat.mul_le_mul_right (capacity m) wide
  have r := warmup_sum d wide m
  rw [Nat.mul_assoc 20 d.F] at f
  rw [Nat.mul_assoc 10 d.F] at r
  omega

theorem date_recurrence (d : Timing p) (wide : 20*d.F ≤ d.A) (n : Nat) :
    date d 1 (n+1) = 4*date d 1 n + 3*(d.A-10*d.F+7) := by
  have a := date_sum d (h:=1) (by decide) n
  have b := date_sum d (h:=1) (by decide) (n+1)
  rw [Nat.mul_one,Nat.mul_one] at a b
  rw [Nat.pow_succ,←Nat.mul_assoc 2,←Nat.mul_assoc d.A] at b
  omega

end Rule30.Penta.Twin
