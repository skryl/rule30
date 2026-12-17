import Rule30.BobbinLogicRadixBalance
import Rule30.ForwardLoomBobbinCompare

/-! Recursive quotient readings. The input count consists of the
digits in the list, least significant first, above which the natural
number n is still unspecified. All dates and residual segments are
independent of n. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (rep)
open Branch (Quiet)
open Energy (mass threes)
set_option Elab.async false

def value : Tape → Nat → Nat
  | [],n => n
  | d::s,n => 5*value s n+d.val

def bill : Tape → Nat → Nat
  | [],_ => 0
  | d::s,n => value (d::s) n+bill s n

def work (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => work s n+threes (turns s n).ones

theorem work.join (s : State) (n k : Nat) :
    work s (n+k)=work s n+work (turns s n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,work,ih,turns.add,work,Nat.add_assoc]

theorem value.bound (s : Tape) (n : Nat) : 5^s.length*n≤value s n := by
  induction s with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul,value];exact Nat.le_refl _
  | cons d s ih =>
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc,value]
    exact Nat.le_trans (Nat.mul_le_mul_left 5 ih) (Nat.le_add_right _ _)

theorem value.shift (s : Tape) (n m : Nat) : value s (n+m)=value s n+5^s.length*m := by
  induction s with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul,value,value]
  | cons d s ih =>
    rw [value,value,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc,Nat.mul_add]
    omega

inductive Trace : Register → Tape → Nat → Register → Prop where
  | done (x : Register) : Trace x [] 0 x
  | more {x y : Register} {s : Tape} {k t : Nat} (d : Digit) (a : Fires x k)
      (b : Trace (branch (orbit x k) d) s t y) : Trace x (d::s) (k+1+t) y

variable {x y : Register} {t : Nat} {s : Tape}

theorem Trace.real (h : Trace x s t y) (n : Nat) :
    turns (input x (value s n)) t=input y n := by
  induction h with
  | done => rfl
  | more d a _ ih => rw [value,turns.add,a.transition,ih]

theorem Trace.verdict (h : Trace x s t y) (n : Nat) :
    drains (input x (value s n)) ↔ drains (input y n) := by
  rw [Depth.drop _ t,h.real]

theorem Trace.charge (h : Trace x s t y) (n : Nat) :
    bill s n≤work (input x (value s n)) t := by
  induction h with
  | done => exact Nat.le_refl _
  | @more x y s k t d a _ ih =>
    rw [bill,value,work.join,work,a.transition]
    have p := cost a (5*value s n+d.val)
    omega

theorem Trace.append {z : Register} {u : Nat} {d : Tape}
    (a : Trace x s t y) (b : Trace y d u z) : Trace x (s++d) (t+u) z := by
  induction a with
  | done => rw [List.nil_append,Nat.zero_add];exact b
  | more i h _ ih => rw [List.cons_append,Nat.add_assoc];exact more _ h (ih b)

/-- If two positive high parts give opposite verdicts, the source
must first read every lower digit. These same sweeps implement the
same quotient transition for any replacement high part. -/
theorem demand (x : Register) (s : Tape) (m n : Nat) (a : 0<m) (b : 0<n)
    (h : drains (input x (value s m))) (g : ¬drains (input x (value s n))) :
    ∃t y,Trace x s t y ∧ drains (input y m) ∧ ¬drains (input y n) := by
  induction s generalizing x with
  | nil => exact ⟨0,x,Trace.done _,h,g⟩
  | cons d s ih =>
    have l := value.bound s m
    have r := value.bound s n
    have p := Nat.mul_pos (Nat.pow_pos (by decide : 0<5) (n:=s.length)) a
    have q := Nat.mul_pos (Nat.pow_pos (by decide : 0<5) (n:=s.length)) b
    rw [value] at h g
    obtain ⟨k,f⟩ := necessary x _ _ (by omega) (by omega) h g
    rw [Depth.drop _ (k+1),f.transition] at h g
    obtain ⟨t,y,z,v⟩ := ih _ h g
    exact ⟨k+1+t,y,Trace.more d f z,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
