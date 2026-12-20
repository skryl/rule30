import Rule30.RingScan

/-!
A limit on two adjacent unary lanes in a vertical profile. On any
finite interval of inverse scans, crossing one ray can at most double
a period and cannot delay its onset. Hence the final defect before
a long periodic train cannot advance into that train at fixed width.
The defect can move earlier or disappear. The result also applies
when the input and output trains have different periods.
-/

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Edge
open RingScan
set_option Elab.async false
set_option maxHeartbeats 2000000

def pin (x : Tape) (n j : Nat) := state (passes x j) n

def Flat (x : Tape) (n p lo hi : Nat) := ∀ i, lo≤i → i+p<hi →
  pin x n i=pin x n (i+p)

def Last (x : Tape) (n p i hi : Nat) :=
  pin x n i≠pin x n (i+p) ∧ Flat x n p (i+1) hi

variable {x : Tape} {n w p q i j lo hi : Nat}

private theorem pair (a b c : Bool) :
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide +revert

theorem Flat.constant (h : Flat x n p lo hi) (a : lo≤i) (b : i+j+p<hi) :
    (passes x (i+j) n ^^ passes x (i+j+p) n)=(passes x i n ^^ passes x (i+p) n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : state (passes x (i+j)) n=state (passes x (i+j+p)) n :=
      h _ (by omega) (by omega)
    rw [show i+(j+1)+p=i+j+p+1 by omega,Nat.add_assoc i j 1 |>.symm,
      passes,passes,emitted,emitted,e,pair,ih (by omega)]

theorem Flat.next (h : Flat x n p lo hi)
    (a : passes x lo n=passes x (lo+p) n) : Flat x (n+1) p lo hi := by
  intro k l u
  have e := h.constant (i:=lo) (j:=k-lo) (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_of_le l,a] at e
  have v : passes x k n = passes x (k+p) n := by simpa using e
  have z : state (passes x k) n=state (passes x (k+p)) n := h _ l u
  rw [pin,pin,state,state,z,v]

theorem Flat.double (h : Flat x n p lo hi) : Flat x (n+1) (2*p) lo hi := by
  intro k l u
  have e := h.constant (i:=k) (j:=p) l (by omega)
  have f : ∀ a b c : Bool, (b ^^ c)=(a ^^ b) → a=c := by decide
  have z : state (passes x k) n=state (passes x (k+p+p)) n :=
    (h _ l (by omega)).trans (h _ (by omega) (by omega))
  rw [show k+2*p=k+p+p by omega,pin,pin,state,state,z,f _ _ _ e]

theorem Flat.cross (w : Nat) (h : Flat x n p lo hi) : Flat x (n+w) (p*2^w) lo hi := by
  induction w with
  | zero => simpa using h
  | succ w ih =>
    rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact ih.double

theorem Flat.restored (h : Flat x n p lo hi)
    (e : ∀ k<w,passes x lo (n+k)=passes x (lo+p) (n+k)) : Flat x (n+w) p lo hi := by
  induction w with
  | zero => exact h
  | succ w ih =>
    rw [←Nat.add_assoc]
    exact (ih fun k l => e k (by omega)).next (e _ (by omega))

theorem Flat.before (h : Flat x n p lo hi) (pos : 0<p)
    (e : Last x n q i hi) (l : i+q+p<hi) : i<lo := by
  apply Nat.lt_of_not_ge
  intro c
  exact e.1 ((h i (by omega) (by omega)).trans ((e.2 (i+p) (by omega)
    (by omega)).trans ((show pin x n (i+p+q)=pin x n (i+q+p) by rw [Nat.add_right_comm]).trans
      (h (i+q) (by omega) l).symm)))

theorem last_cannot_advance (h : Flat x n p (i+1) hi) (pos : 0<p)
    (e : Last x (n+w) q j hi) (long : j+q+p*2^w<hi) : j≤i :=
  Nat.le_of_lt_succ ((h.cross w).before (Nat.mul_pos pos (Nat.pow_pos (by decide))) e long)

theorem fixed_stock (h : Flat x n p (i+1) hi)
    (a : ∀ k<w,passes x (i+1) (n+k)=passes x (i+1+p) (n+k))
    (e : Last x (n+w) p j hi) (long : j+p<hi) : j≤i := by
  apply Nat.le_of_not_gt
  intro c
  exact e.1 (h.restored a j (by omega) long)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Edge
