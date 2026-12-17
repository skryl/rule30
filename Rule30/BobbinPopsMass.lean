import Rule30.BobbinPopsTrace

/-! Account for emitted highs over all cyclic shifts of one command period. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {s : State} {f : Stream} {i j h k m n : Nat}

def pay (r : Digit) : Nat := (put 0 r).length

def total (f : Stream) : Nat → Nat
  | 0 => 0
  | k+1 => total f k+pay (f k)

theorem pay.exact (q r : Digit) : (put q r).length=pay r := by
  decide +revert +kernel

theorem pay.bound (r : Digit) : pay r≤2 := by
  decide +revert +kernel

theorem pay.max (r : Digit) : pay r=2 ↔ r=4 := by
  decide +revert +kernel

theorem total.bound (f : Stream) (k : Nat) : total f k≤2*k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [total]; have := pay.bound (f k); omega

theorem total.max (a : total f k=2*k) (l : i<k) : f i=4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total] at a
    have := total.bound f k
    have := pay.bound (f k)
    by_cases h : i=k
    · rw [h,←pay.max];omega
    exact ih (by omega) (by omega)

theorem emitted.length (s : State) (f : Stream) (k : Nat) :
    (emitted s f k).ones.length=total f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [emitted,block.tip,send.append,send.cons,send.nil,total]
    simpa [pre,pay.exact] using ih

theorem total.add (f : Stream) (k n : Nat) :
    total f (k+n)=total f k+total (fun i => f (k+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

theorem total.mono (f : Stream) (l : k≤n) : total f k≤total f n := by
  have e := total.add f k (n-k)
  rw [Nat.add_sub_of_le l] at e
  omega

theorem Period.shift (p : Period f n) : (fun j => f (n+j))=f := by
  funext j
  rw [Nat.add_comm,p j]

theorem Period.mass (p : Period f n) (u : Nat) :
    total (fun i => f (u+i)) n=total f n := by
  have e := total.add f n u
  rw [p.shift,Nat.add_comm n u,total.add] at e
  omega

theorem Period.multiple (p : Period f n) (t : Nat) :
    total f (t*n)=t*total f n := by
  induction t with
  | zero => rw [Nat.zero_mul,Nat.zero_mul,total]
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul,total.add,p.mass,ih]

theorem Period.balance (p : Period f n) (r : Period f m)
    (a : 0<m) (b : total f m=m) : total f n=n := by
  have e := p.multiple m
  rw [Nat.mul_comm m n,r.multiple,b,Nat.mul_comm n m] at e
  exact Nat.eq_of_mul_eq_mul_left a e.symm

theorem Period.times (p : Period f n) (i t : Nat) : f (i+t*n)=f i := by
  induction t with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ t ih => rw [Nat.succ_mul,←Nat.add_assoc,p _,ih]

theorem Period.mod (p : Period f n) (a j : Nat) : f (a+j%n)=f (a+j) := by
  have e := p.times (a+j%n) (j/n)
  rw [Nat.add_assoc,Nat.mul_comm (j/n),Nat.mod_add_div] at e
  exact e.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
