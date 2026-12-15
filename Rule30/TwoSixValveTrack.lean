import Rule30.TwoSixValveMuxResult

/-!
An alternative to direct service of the routed comparison line.
For a binary tape with power-of-two antiperiod, one window of
that length determines the entire phase. A trailing window gives
a causal detector. Only one moving site is sampled.
-/
namespace Rule30.Two.Six.Valve.Track
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

def Anti (x : Tape) (p : Nat) := ∀ t, x (t+p)=(!x t)

def window (x : Tape) (a p : Nat) := List.ofFn fun j : Fin p => x (a+j.val)

/-- Uses only the p ticks strictly before b if p ≤ b. -/
def prior (x : Tape) (b p : Nat) := List.ofFn fun j : Fin p => !(x (b-p+j.val))

def pulse (x : Tape) (r : List Bool) (b : Nat) :=
  decide (r.length≤b) && (prior x b r.length == r)

variable {x y : Tape} {a b p i k n : Nat}

theorem Anti.prior_eq (h : Anti x p) (l : p≤b) : prior x b p=window x b p := by
  unfold prior window
  congr 1
  funext j
  rw [←h,show b-p+j.val+p=b+j.val by omega]

theorem causal (r : List Bool) (g : ∀ k, b-r.length≤k → k<b → x k=y k) :
    pulse x r b=pulse y r b := by
  by_cases l : r.length≤b
  · have e : prior x b r.length=prior y b r.length := by
      unfold prior
      congr 1
      funext j
      rw [g _ (by omega) (by omega)]
    rw [pulse,pulse,e]
  simp [pulse,l]

theorem Anti.twice (h : Anti x p) (a n : Nat) :
    x (a+p*2*n)=x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show a+(p*2*n+p*2)=a+p*2*n+p+p by omega,
      h,h,Bool.not_not,ih]

theorem Anti.odd (h : Anti x p) (a n : Nat) (l : n%2=1) :
    x (a+p*n)≠x a := by
  have e : a+p*n=a+p*2*(n/2)+p := by
    conv => lhs;rhs;rhs;rw [show n=2*(n/2)+1 by omega]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.add_assoc]
  rw [e,h,h.twice]
  cases x a <;> decide

theorem Anti.extends (h : Anti x (2^i)) (g : window x (a+k) (2^i)=window x a (2^i))
    (m : Nat) : x (a+k+m)=x (a+m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases l : m<2^i
    · have y := congrArg (fun w : List Bool => w[m]?) g
      simp only [window,List.getElem?_eq_getElem (show m<(List.ofFn
        (fun j : Fin (2^i) => x (a+k+j.val))).length by simpa using l),
        List.getElem?_eq_getElem (show m<(List.ofFn
        (fun j : Fin (2^i) => x (a+j.val))).length by simpa using l),
        List.getElem_ofFn,Option.some.injEq] at y
      exact y
    have y := ih (m-2^i) (by have := Nat.two_pow_pos i;omega)
    rw [show a+k+m=a+k+(m-2^i)+2^i by omega,
      show a+m=a+(m-2^i)+2^i by omega,h,h,y]

theorem Anti.multiple (h : Anti x (2^i)) (g : window x (a+k) (2^i)=window x a (2^i))
    (n : Nat) : x (a+k*n)=x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show a+(k*n+k)=a+k+k*n by omega,h.extends g,ih]

theorem Anti.small (h : Anti x (2^i)) (g : window x (a+k) (2^i)=window x a (2^i))
    {j : Nat} (l : j≤i+1) : 2^j ∣ k := by
  induction j with
  | zero => exact Nat.one_dvd _
  | succ j ih =>
    obtain ⟨d,rfl⟩ := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one d with v|v
    · rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero v)
    have e := h.multiple g (2^(i-j))
    rw [Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega)] at e
    exact False.elim (h.odd a d v e)

theorem Anti.iff (h : Anti x (2^i)) (a k : Nat) :
    window x (a+k) (2^i)=window x a (2^i) ↔ 2^(i+1) ∣ k := by
  refine ⟨fun t => h.small t (Nat.le_refl _),?_⟩
  rintro ⟨d,rfl⟩
  unfold window
  congr 1
  funext j
  rw [Nat.pow_succ,show a+2^i*2*d+j.val=a+j.val+2^i*2*d by omega,h.twice]

theorem Anti.detect (h : Anti x (2^i)) (l : 2^i≤b) (d : a≤b) :
    pulse x (window x a (2^i)) b=true ↔ 2^(i+1) ∣ b-a := by
  have e := h.iff a (b-a)
  rw [Nat.add_sub_of_le d] at e
  simp only [pulse,show (window x a (2^i)).length=2^i by simp [window],h.prior_eq l,
    decide_eq_true l,Bool.true_and,beq_iff_eq,e]

theorem antiperiod {s : Board} (h : Calibrated s) (i : Nat) :
    Anti (Pipe.live s (s.tap i)) (2^i) := by
  intro a
  exact Bool.eq_not_of_ne (Mux.Boot.flip h a i)

end Rule30.Two.Six.Valve.Track
