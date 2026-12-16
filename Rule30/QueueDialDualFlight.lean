import Rule30.QueueDialDualEdit

/-! Between the two possible samples, every intervening tick on
the diagnostic fork misses all clock templates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
open Vote (Bits)
open Ruler (frame)
open Plan.Packed (ones ones_bit)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

def patterns := [Common.template false false,Common.template false true,
  Common.template true false,Common.template true true,
  template false false,template false true,template true false,template true true] ++ listing

def grid (z : Nat) := Fast.Film.grid z 58 17
def col (z i : Nat) := (grid z).col (59-i)
def line (z w i : Nat) := if w.testBit i then col z i else ones delay ^^^ col z i

def hits (z w : Nat) : List Nat → Nat
  | [] => ones delay
  | i::is => line z w i &&& hits z w is

def clean (z : Nat) := patterns.all fun u => hits z u cells≤1

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

variable (v : Bits)

theorem checks :
    changed v<2^58 ∧ arrival v<2^58 ∧ clean (changed v)=true ∧
    ∀i:Fin 58,
      (col (changed v) i.val).testBit 0=(changed v).testBit i.val ∧
      (col (changed v) i.val).testBit delay=(arrival v).testBit i.val ∧
      (((col (changed v) i.val)>>>1) &&& ones delay) =
        ((col (changed v) i.val ^^^
          (col (changed v) (i.val+1) ||| col (changed v) (i.val+2))) &&& ones delay) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem high (t i : Nat) (l : 58≤i) :
    (Ray.walk (changed v) t).testBit i=false := by
  induction t generalizing i with
  | zero =>
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks v).1 (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem bit (t i : Nat) (h : t≤delay) :
    (Ray.walk (changed v) t).testBit i=(col (changed v) i).testBit t := by
  induction t generalizing i with
  | zero =>
    by_cases u : i<58
    · exact ((checks v).2.2.2 ⟨i,u⟩).1.symm
    have l : col (changed v) i=0 := by
      unfold col
      rcases show 59-i=0 ∨ 59-i=1 by omega with a|a <;> rw [a] <;> rfl
    rw [high _ _ _ (by omega),l,Nat.zero_testBit]
  | succ t ih =>
    by_cases u : i<58
    · rw [Ray.walk,Ray.hop_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      have q := congrArg (fun z : Nat => z.testBit t) ((checks v).2.2.2 ⟨i,u⟩).2.2
      simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : t<delay),Bool.and_true,
        Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_or] at q
      rw [Nat.add_comm 1 t] at q
      exact q.symm
    have l : col (changed v) i=0 := by
      unfold col
      rcases show 59-i=0 ∨ 59-i=1 by omega with a|a <;> rw [a] <;> rfl
    rw [high _ _ _ (by omega),l,Nat.zero_testBit]

theorem reached : Fast.Top (frame (fork v) delay) 18 (arrival v) := by
  intro i
  rw [(edited v).run]
  by_cases l : i<58
  · rw [bit _ _ _ (by omega)]
    exact ((checks v).2.2.2 ⟨i,l⟩).2.1
  rw [high _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (checks v).2.1 (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem observed (t i : Nat) (h : t<delay) :
    Solo.view (frame (fork v) t) (Common.pin+↑i)=(col (changed v) i).testBit t := by
  rw [Solo.view,show Common.pin+↑i-Tall.base+5=18+↑i by unfold Tall.base;omega,
    (edited v).run,bit _ _ _ (by omega)]

private theorem marked (w t : Nat) (h : t<delay) (xs : List Nat) (u : ∀i∈xs,i<58)
    (a : ∀i∈xs,Solo.view (frame (fork v) t) (Common.pin+↑i)=w.testBit i) :
    (hits (changed v) w xs).testBit t=true := by
  induction xs with
  | nil => rw [hits,ones_bit,decide_eq_true h]
  | cons i xs ih =>
    have q := a i (by simp)
    rw [observed _ _ _ h] at q
    rw [hits,Nat.testBit_and,ih (fun j l => u j (by simp [l]))
      (fun j l => a j (by simp [l])),Bool.and_true,line]
    split
    · exact q.trans (by assumption)
    rw [Nat.testBit_xor,ones_bit,decide_eq_true h,q,Bool.true_xor]
    rename_i r
    simp [r]

theorem quiet (t : Nat) (l : 0<t) (h : t<delay) (u : Nat) (p : u∈patterns) :
    seen (Solo.view (frame (fork v) t)) u=false := by
  rw [←Bool.not_eq_true]
  intro a
  simp only [seen,List.all_eq_true,beq_iff_eq] at a
  have z := marked v u t h cells (fun _ e => List.mem_range.mp (List.mem_filter.mp e).1) a
  have q := List.all_eq_true.mp (checks v).2.2.1 u p
  simp only [decide_eq_true_eq] at q
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt q
    (Nat.lt_of_lt_of_le (show 1<2^1 by decide) (Nat.pow_le_pow_right (by decide) l)))] at z
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
