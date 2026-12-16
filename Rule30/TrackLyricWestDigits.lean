import Rule30.TrackLyricWestEmpty

/-! Rank recovery from elapsed time alone. Mask off the bottom bit of
each octal digit. The first even digit is the exact command number.
Multiplication by seven stretches the run of retained ones into a binary
suffix of ones. XOR with the successor finds its length in one word. -/
namespace Rule30.TrackLyric.West.Digits
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 900

def mask (n : Nat) := 8^n/7
def packed (n q : Nat) := q &&& mask n
def first (q : Nat) :=
  let x := 7*packed (Empty.width q) q
  (x ^^^ (x+1)).log2/3
def index (p : CTS.Program) (t : Nat) := first (t/period p)

variable {p : CTS.Program} {w v : Word} {n k m q t : Nat}

theorem columns (n : Nat) : 8^n=7*mask n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mask at *
    rw [Nat.pow_succ]
    omega

theorem strip (n : Nat) : mask (n+1)=8*mask n+1 := by
  have h := columns (n+1)
  rw [Nat.pow_succ,columns n] at h
  omega

theorem shift (n : Nat) (a : q%2=1) :
    packed (n+1) q=8*packed n (q/8)+1 := by
  have d : packed (n+1) q/8=packed n (q/8) := by
    rw [packed,packed,Nat.and_div_two_pow (n:=3),strip]
    exact congrArg (q/8 &&& ·) (show (8*mask n+1)/8=mask n by omega)
  have e : packed (n+1) q%8=1 := by
    rw [packed,Nat.and_mod_two_pow (n:=3),strip]
    change (q%8 &&& (8*mask n+1)%8)=1
    rw [show (8*mask n+1)%8=1 by omega,Nat.and_two_pow_sub_one_eq_mod _ 1]
    change q%8%2=1
    omega
  omega

theorem parity (h : q+(Queue.body w+1)=scale (k+1) v) :
    q%2=1 ∧ q/8+(Queue.body w.tail+1)=scale k v := by
  rw [scale,Nat.pow_succ',Nat.mul_assoc,←scale] at h
  cases w with
  | nil =>
    rw [Queue.body] at h
    change _ ∧ q/8+(0+1)=_
    omega
  | cons b w =>
    rw [Queue.body] at h
    change _ ∧ q/8+(Queue.body w+1)=_
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega

theorem coding (h : q+(Queue.body w+1)=scale k v) (l : q<8^n) :
    ∃a,7*packed n q+1=8^k*(2*a+1) := by
  induction k generalizing n w q with
  | zero =>
    rw [scale,Nat.pow_zero,Nat.one_mul] at h
    have y := Queue.twice w
    have z := Queue.twice v
    have r : packed n q%2≠1 :=
      fun f => show False by have := (Nat.and_mod_two_eq_one.mp f).1;omega
    exact ⟨7*(packed n q/2),by rw [Nat.pow_zero,Nat.one_mul];omega⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := parity h
    cases n with
    | zero => rw [Nat.pow_zero] at l;omega
    | succ n =>
      rw [Nat.pow_succ] at l
      obtain ⟨c,d⟩ := ih b (n:=n) (by omega)
      exact ⟨c,by rw [shift n a,Nat.pow_succ',Nat.mul_assoc,←d];omega⟩

theorem carry (h : q+1=2^n*(2*m+1)) : (q ^^^ (q+1))+1=2^(n+1) := by
  have low (x : Nat) : (x ^^^ (x+1))%2=1 := by
    rw [Nat.xor_mod_two_pow (n:=1)]
    change (x%2 ^^^ (x+1)%2)=1
    rcases Nat.mod_two_eq_zero_or_one x with d|d
    · rw [d,show (x+1)%2=1 by omega];rfl
    rw [d,show (x+1)%2=0 by omega];rfl
  induction n generalizing q with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    have d : (q ^^^ (q+1))/2=0 := by
      rw [Nat.xor_div_two,show (q+1)/2=q/2 by omega,Nat.xor_self]
    have := low q
    rw [show (2:Nat)^(0+1)=2 by rfl]
    omega
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have a := ih (q:=q/2) (by omega)
    have b : (q ^^^ (q+1))/2+1=2^(n+1) := by
      rw [Nat.xor_div_two,show (q+1)/2=q/2+1 by omega]
      exact a
    have := low q
    rw [Nat.pow_succ]
    omega

theorem fits (q : Nat) : q<8^(Empty.width q) := by
  by_cases h : q=0
  · subst q;exact Nat.pow_pos (by decide)
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul]
  exact (Nat.log2_lt h).mp (by unfold Empty.width;omega)

theorem decoded (h : q+(Queue.body w+1)=scale k v) : first q=k := by
  obtain ⟨m,e⟩ := coding h (fits q)
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul] at e
  have d := carry e
  rw [Nat.pow_succ] at d
  have hi := Nat.two_pow_pos (3*k)
  let x := 7*packed (Empty.width q) q
  change (x ^^^ (x+1))+1=_ at d
  have nz : (x ^^^ (x+1))≠0 := by omega
  have a : 3*k≤(x ^^^ (x+1)).log2 := (Nat.le_log2 nz).mpr (by omega)
  have b : (x ^^^ (x+1)).log2<3*k+1 := (Nat.log2_lt nz).mpr (by rw [Nat.pow_succ];omega)
  change (x ^^^ (x+1)).log2/3=k
  omega

theorem command (o : opening p w k t) : index p t=k :=
  decoded (measured o).2

end Rule30.TrackLyric.West.Digits
