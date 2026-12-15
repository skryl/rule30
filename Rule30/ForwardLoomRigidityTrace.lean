import Rule30.CompassQueueFastBand
import Rule30.CenterGap

/-! Small certified exclusions on strips moving at speed one.
A width m word determines its successor at width m−2. Conversely
a successor and the two upper bits determine a unique predecessor. -/
namespace Rule30.ForwardLoom.Rigidity
open Center.Reverse (word short)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (hop hop_bit)

def read (x : Row) (j : Int) (t w : Nat) := word (frame x t) j w

theorem small (x : Row) (j : Int) (t w : Nat) : read x j t w<2^w := short ..

theorem crop (x : Row) (j : Int) (t : Nat) {m n : Nat} (h : m≤n) :
    read x j t n%2^m=read x j t m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases g : i<m
  · simp [g,read,Center.word_bit _ _ g,Center.word_bit _ _ (show i<n by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small x j t m)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [g]

theorem shift (x : Row) (j : Int) (t : Nat) :
    frame x (t+1) j=localRule (frame x t j) (frame x t (j+1)) (frame x t (j+2)) := by
  rw [frame,run,Rule30.step,frame,frame,frame]
  congr 2 <;> omega

theorem later (x : Row) (j : Int) (t n : Nat) :
    read x j (t+1) n=hop (read x j t (n+2))%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases g : i<n
  · rw [hop_bit]
    simp only [read,Center.word_bit _ _ g,Center.word_bit _ _ (show i<n+2 by omega),
      Center.word_bit _ _ (show i+1<n+2 by omega),Center.word_bit _ _ (show i+2<n+2 by omega),
      shift x (j+↑i),decide_eq_true g,Bool.true_and]
    congr 2 <;> omega
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small x j (t+1) n)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [g]

def prev (z : Nat) : Nat → Nat → Nat
  | 0,u => u
  | n+1,u => prev z n (2*u+
      (localRule (z.testBit n) (u.testBit 0) (u.testBit 1)).toNat)

private theorem undo (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem backward (y z n : Nat) (a : ∀i<n,z.testBit i=(hop y).testBit i) :
    prev z n (y/2^n)=y := by
  induction n with
  | zero => simp [prev]
  | succ n ih =>
    rw [prev,a _ (by omega),hop_bit,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.add_zero,show n+1+1=n+2 by rfl,undo,Nat.shiftRight_eq_div_pow]
    have h : (y.testBit n).toNat=y/2^n%2 := by
      rw [←Nat.shiftRight_eq_div_pow,←Nat.add_zero n,←Nat.testBit_shiftRight,
        Nat.testBit_zero,Nat.add_zero]
      cases e : y>>>n%2 with
      | zero => simp
      | succ v =>
        have : v=0 := by have := Nat.mod_lt (y>>>n) (by decide : 0<2);omega
        simp [this]
    rw [h,Nat.pow_succ,←Nat.div_div_eq_div_mul,
      show 2*(y/2^n/2)+y/2^n%2=y/2^n by omega]
    exact ih (fun _ h => a _ (by omega))

theorem earlier (x : Row) (j : Int) (t n : Nat) :
    prev (read x j (t+1) n) n (read x j t (n+2)/2^n)=read x j t (n+2) := by
  apply backward
  intro i hi
  rw [later,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem split (x : Row) (j : Int) (t m h : Nat) :
    ∃u<2^h, read x j t (m+h)=read x j t m+2^m*u := by
  let y := read x j t (m+h)
  have l : y<2^m*2^h := by rw [←Nat.pow_add];exact small ..
  refine ⟨y/2^m,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by rwa [Nat.mul_comm]),?_⟩
  rw [←crop x j t (Nat.le_add_right m h)]
  exact (Nat.mod_add_div _ _).symm

end Rule30.ForwardLoom.Rigidity
