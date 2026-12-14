import Rule30.WatchFifteen

/-!
A full period of the wall is a transparent fifteen-cell block.
An arbitrary number of blocks can precede a silent computation.
-/
namespace Rule30.Watched.Control.Fifteen

open Store

private def row : Nat → Nat
  | 0 => 16332 | 1 => 16502 | 2 => 24722 | 3 => 12798 | 4 => 23043
  | 5 => 19204 | 6 => 31119 | 7 => 3792 | _ => 4696

private def pad (t x : Nat) := row (t%9)+32768*x

def block (x : Nat) := 16332+32768*x

def pack : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => block (pack n x)

theorem combine (n k x : Nat) : pack (n+k) x=pack n (pack k x) := by
  induction n with
  | zero => rw [Nat.zero_add,pack]
  | succ n ih => rw [Nat.succ_add,pack,ih,pack]

theorem extract (n x : Nat) : pack n x >>> (15*n)=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (15*n),Nat.shiftRight_add,pack,
      show block (pack n x) >>> 15=pack n x by rw [block,Nat.shiftRight_eq_div_pow];omega,ih]

theorem count (n x : Nat) {i : Nat} (h : i<n) :
    (pack n x >>> (15*i))%32768=16332 := by
  rw [show n=i+(n-i-1+1) by omega,combine,extract,pack,block];omega

private theorem drop (x : Nat) (c : Bool) :
    tick c x >>> 15=tick (x.testBit 14) (x >>> 15) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,tick_next x _ 14,tick_zero,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,show 15+(i+1)=15+i+1 by omega,tick_next,tick_next (x >>> 15)]
    simp only [Nat.testBit_shiftRight,Nat.add_assoc]

private theorem single {t x : Nat} (e : (clock t || !x.testBit 0)=true) :
    (clock t || !(pad t x).testBit 0)=true ∧
    tick (clock t) (pad t x)=pad (t+1) (tick (clock t) x) := by
  have bound : row (t%9)<32768 :=
    (show ∀ k : Fin 9,row k.val<32768 by decide) ⟨_,by omega⟩
  have a : ∀ k : Fin 9, ∀ i : Fin 2, (clock k.val || !i.val.testBit 0)=true →
      let x := pad k.val i.val
      (clock k.val || !x.testBit 0)=true ∧ x.testBit 14=clock k.val ∧
        tick (clock k.val) x%2^15=row ((k.val+1)%9) := by decide +kernel
  have z : (clock (t%9) || !(x%2).testBit 0)=true := by
    rw [←initial x 1 0 (by decide)]
    simpa only [clock,Nat.mod_mod] using e
  obtain ⟨b,c,d⟩ := a ⟨t%9,by omega⟩ ⟨x%2,by omega⟩ z
  simp only [pad,clock,Nat.mod_mod,show (t%9+1)%9=(t+1)%9 by omega] at b c d
  have h : Match (pad t x) (pad t (x%2)) 16 := by
    rw [show pad t (x%2)=pad t x%2^16 by unfold pad;omega]
    exact initial _ _
  refine ⟨by rw [h 0 (by decide)];exact b,?_⟩
  have g : tick (clock t) (pad t x) / 2^15=tick (clock t) x := by
    rw [←Nat.shiftRight_eq_div_pow,drop,(h 14 (by decide)).trans c,Nat.shiftRight_eq_div_pow,
      show pad t x / 2^15=x by unfold pad;omega]
    rfl
  have v := Nat.mod_add_div (tick (clock t) (pad t x)) (2^15)
  rw [g,(h.tick (clock t)).clip] at v
  rw [show tick (clock t) (pad t (x%2))%2^15=row ((t+1)%9) from d] at v
  exact v.symm

private theorem pad_window {n t x : Nat} (h : Twelve.allowed (window t n) x=true) :
    Twelve.allowed (window t n) (pad t x)=true ∧
    feed (window t n) (pad t x)=pad (t+n) (feed (window t n) x) := by
  induction n generalizing t x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [window,Twelve.allowed,Bool.and_eq_true] at h
    obtain ⟨b,d⟩ := single h.1
    rw [window,Twelve.allowed,b,d,Bool.true_and,feed,d,feed,show t+n.succ=t+1+n by omega]
    exact ih h.2

theorem through {r x : Nat} (h : safe r x=true) (k : Nat) :
    safe r (pack k x)=true ∧ go r (pack k x)=pack k (go r x) := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := pad_window (t:=0) (n:=9*r) (x:=pack k x) ih.1
    have p (x : Nat) : pad (0+9*r) x=block x := by
      rw [pad,show (0+9*r)%9=0 by omega];rfl
    rw [p] at b
    rw [pack,pack,←ih.2]
    exact ⟨a,b⟩

theorem shifted {r x : Nat} (h : safe r (block x)=true) (k : Nat) :
    safe r (pack (k+1) x)=true ∧ go r (pack (k+1) x)=pack k (go r (block x)) := by
  rw [combine]
  exact through h k

end Rule30.Watched.Control.Fifteen
