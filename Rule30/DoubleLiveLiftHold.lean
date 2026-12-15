import Rule30.DoubleLiveLift

/-!
Observe the direction ray at the slower rate that preserves the
whole unary word and its marker. The next toggle is the zero flag.
-/
namespace Rule30.Two.Lift
open Ladder (Field P beat)

def Hold (x : Row) (n : Nat) (a : Int) (b : Bool) (k : Nat) :=
  (∀ t≤k, slow x n t a=b) ∧ slow x n (k+1) a=(!b)

def flag (x : Row) (n : Nat) (a : Int) := x a ^^ slow x n 1 a

def left (x : Row) (n : Nat) (a : Int) (i : Nat) :=
  Odometer.first (fun k => flag (slow x n k) n a) (P i)

variable {x : Row} {r : Nat → Int} {i k n m : Nat} {a : Int} {b : Bool}

theorem toggle (h : Field r x) (n i t : Nat) :
    slow x n (t+P i) (r (level n i))=(!slow x n t (r (level n i))) := by
  rw [slow,slow,Nat.mul_add,power_add,h.toggle]

theorem Hold.raw (h : Hold x n a b k) : x a=b := by
  simpa only [slow_zero] using h.1 0 (Nat.zero_le _)

theorem Hold.zero (h : Hold x n a b k) :
    flag x n a=decide (k=0) ∧ slow x n 1 a=(b ^^ decide (k=0)) := by
  rw [flag,h.raw]
  by_cases e : k=0
  · subst k
    rw [h.2]
    cases b <;> decide
  rw [h.1 1 (by omega),decide_eq_false e,Bool.xor_false,Bool.xor_self]
  exact ⟨rfl,rfl⟩

theorem Hold.forward (h : Hold x n a b k) (u : Nat) (l : u≤k) :
    Hold (slow x n u) n a b (k-u) := by
  constructor
  · intro t g
    rw [←slow_add,h.1 _ (by omega)]
  rw [←slow_add,show u+(k-u+1)=k+1 by omega,h.2]

theorem Hold.read (h : Hold x n a b k) (g : k<P i) : left x n a i=k := by
  let f (u : Nat) := flag (slow x n u) n a
  let j := left x n a i
  obtain ⟨_,v,w⟩ := Odometer.first_spec f (P i)
  have z (t : Nat) (e : t≤k) : f t=decide (t=k) :=
    (h.forward t e).zero.1.trans (decide_eq_decide.mpr (by omega))
  by_cases p : k<j
  · have l : f k=false := v k p
    rw [z _ (by omega),decide_eq_true rfl] at l
    contradiction
  by_cases p' : j=k
  · exact p'
  have a : f j=false := by rw [z _ (by omega),decide_eq_false p']
  have d : j=P i := w a
  omega

theorem complement (h : Field r x) (g : Hold x n (r (level n i)) b k) :
    Hold (slow x n (P i)) n (r (level n i)) (!b) k := by
  constructor
  · intro t l
    rw [←slow_add,Nat.add_comm,toggle h,g.1 t l]
  rw [←slow_add,Nat.add_comm,toggle h,g.2]

theorem acquire (h : Field r x)
    (u : ∀ t≤m, slow x n t (r (level n i))=x (r (level n i))) :
    ∃ k, k<2*P i ∧ m<P i ∧ Hold (slow x n k) n (r (level n i)) true m := by
  let a := r (level n i)
  let f (t : Nat) := decide (slow x n t a≠x a)
  let l := Odometer.first f (P i)
  obtain ⟨v,prior,last⟩ := Odometer.first_spec f (P i)
  change l≤P i at v
  have hit : slow x n l a≠x a := by
    intro e
    have z : f l=false := decide_eq_false (by simp [e])
    have q : l=P i := last z
    have p := toggle h n i 0
    rw [Nat.zero_add,slow_zero,←q] at p
    change slow x n l a=(!x a) at p
    rw [e] at p
    exact (show ∀ b : Bool, b≠(!b) by decide) _ p
  have lower : m<l := by
    by_cases c : m<l
    · exact c
    exact False.elim (hit (u _ (by omega)))
  let d := l-m-1
  have g : Hold (slow x n d) n a (x a) m := by
    constructor
    · intro t p
      have q : f (d+t)=false := prior _ (by unfold d;omega)
      rw [←slow_add]
      exact Classical.byContradiction (of_decide_eq_false q)
    rw [←slow_add,show d+(m+1)=l by unfold d;omega]
    exact (show ∀ x y : Bool, x≠y → x=(!y) by decide) _ _ hit
  have p : d<P i := by unfold d;omega
  cases e : x a
  · rw [e] at g
    have j := (h.after (stride n*d))
    exact ⟨d+P i,by omega,by omega,by rw [slow_add];exact complement j g⟩
  rw [e] at g
  exact ⟨d,by omega,by omega,g⟩

def Gate (r : Nat → Int) (x : Row) (lo n i t : Nat) :=
  lo<level n i ∧ t<4*P i ∧ 2*n<P i ∧
    Hold (slow x n t) n (r (level n i)) true (2*n)

theorem gate (h : Field r x) (lo n : Nat) : ∃ i t, Gate r x lo n i t := by
  obtain ⟨w,g⟩ := h.still (stride n*(2*n))
  let i := lo+1+w
  have e (t : Nat) (l : t≤2*n) : slow x n t (r (level n i))=x (r (level n i)) :=
    g _ (by unfold level i;omega) _ (Nat.mul_le_mul_left _ l)
  obtain ⟨k,l,b,a⟩ := acquire h e
  exact ⟨i,k,by unfold level i;omega,by omega,b,a⟩

end Rule30.Two.Lift
