import Rule30.TrackLyricWestProbeMeter

/-! The physical support rank h at a genuine launch satisfies
h−1 = B(w) + 8^k (B(v)+1). Every octal digit of B(w) is even.
Thus the first odd digit of h−1 gives the exact command number,
even while some of the original symbols remain. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Digits (packed mask)
set_option Elab.async false
set_option maxHeartbeats 1300000

def key (h : Nat) := packed (Empty.width h) (h-1)
def index (h : Nat) := ((key h-1) ^^^ key h).log2/3

variable {t k h n : Nat} {v w : Word}

theorem even (a : h%2=0) : packed (n+1) h=8*packed n (h/8) := by
  have d : packed (n+1) h/8=packed n (h/8) := by
    rw [packed,packed,Nat.and_div_two_pow (n:=3),Digits.strip]
    exact congrArg (h/8 &&& ·) (show (8*mask n+1)/8=mask n by omega)
  have e : packed (n+1) h%8=0 := by
    rw [packed,Nat.and_mod_two_pow (n:=3),Digits.strip]
    change (h%8 &&& (8*mask n+1)%8)=0
    rw [show (8*mask n+1)%8=1 by omega,Nat.and_two_pow_sub_one_eq_mod _ 1]
    change h%8%2=0
    omega
  omega

theorem strip (h : Nat) (w : Word) (v : Word) (k : Nat)
    (e : h=Queue.body w+scale (k+1) v) :
    h%2=0 ∧ h/8=Queue.body w.tail+scale k v := by
  rw [scale,Nat.pow_succ',Nat.mul_assoc,←scale] at e
  cases w with
  | nil =>
    rw [Queue.body] at e
    change _ ∧ h/8=0+_
    omega
  | cons a w =>
    rw [Queue.body] at e
    change _ ∧ h/8=Queue.body w+_
    cases a <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;> omega

theorem headKey (e : h=Queue.body w+scale k v) (a : h<8^n) :
    ∃m,packed n h=8^k*(2*m+1) := by
  induction k generalizing n h w with
  | zero =>
    rw [scale,Nat.pow_zero,Nat.one_mul] at e
    have u := Queue.twice w
    have r := Queue.twice v
    cases n with
    | zero => rw [Nat.pow_zero] at a;omega
    | succ n => exact ⟨4*packed n (h/8),by rw [Digits.shift _ (by omega),Nat.pow_zero];omega⟩
  | succ k ih =>
    obtain ⟨p,b⟩ := strip h w v k e
    cases n with
    | zero =>
      rw [Nat.pow_zero] at a
      rw [scale] at e
      have g : 0<8^(k+1)*(Queue.body v+1) := Nat.mul_pos (Nat.pow_pos (n:=k+1) (by decide : 0<8)) (Nat.succ_pos (Queue.body v))
      omega
    | succ n =>
      rw [Nat.pow_succ] at a
      obtain ⟨m,c⟩ := ih b (n:=n) (by omega)
      exact ⟨m,by rw [even p,c,Nat.pow_succ',Nat.mul_assoc]⟩

theorem decoded (e : h=Queue.body w+1+scale k v) : index h=k := by
  have p : h-1=Queue.body w+scale k v := by omega
  obtain ⟨m,c⟩ := headKey p (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Digits.fits h))
  change key h=_ at c
  rw [show (8:Nat)=2^3 by rfl,←Nat.pow_mul] at c
  have z := Nat.two_pow_pos (3*k)
  have b : 0<key h := by rw [c];exact Nat.mul_pos z (Nat.succ_pos _)
  have f := Digits.carry (q:=key h-1) ((Nat.sub_add_cancel b).trans c)
  rw [Nat.sub_add_cancel b,Nat.pow_succ] at f
  let x := (key h-1) ^^^ key h
  change x+1=_ at f
  have nz : x≠0 := by omega
  have l : 3*k≤x.log2 := (Nat.le_log2 nz).mpr (by omega)
  have u : x.log2<3*k+1 := (Nat.log2_lt nz).mpr (by rw [Nat.pow_succ];omega)
  change x.log2/3=k
  omega

end Rule30.TrackLyric.West.Probe
