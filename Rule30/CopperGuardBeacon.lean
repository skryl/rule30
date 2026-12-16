import Rule30.CopperGuardSentinelReplica

/-!
A single unbounded retiming for all the compiled commands.
At rank k only the first k+1 corrections of a nested polarity
sweep are needed. Its next correction is zero or 2^(k+2).
There is no choice of horizon and no input-tape lookup.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Queue.Fast (Clock)
open Pulse (Word)
open GuardBank (adjust adjusted)

variable (c : Clock)

def bias (k : Nat) := adjust c (k+1)
def due (k : Nat) (v : Word) := bias c k+age k v
def anchor (k : Nat) := bias c k+2^(k+1)
def lag (k : Nat) :=
  if c.row (anchor c k) (c.tap (k+2)) then 0 else 2^(k+2)

theorem nextBias (k : Nat) : bias c (k+1)=bias c k+lag c k := by
  rw [bias,adjust,lag,anchor,bias]
  split <;> simp

theorem ahead (k : Nat) (v : Word) : anchor c k<due c k v := by
  rw [anchor,due,age,Nat.pow_succ]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

theorem bound (k : Nat) : bias c k+2≤2^(k+2) := by
  induction k with
  | zero =>
    rw [bias,adjust,adjust]
    split <;> decide
  | succ k ih =>
    rw [nextBias,lag,show k+1+2=k+2+1 by omega,Nat.pow_succ _ (k+2)]
    split <;> omega

theorem coherent (i j : Nat) (h : i≤j) : ∃ d, bias c j=bias c i+2^(i+2)*d := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact ⟨0,by simp⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|e
    · exact ⟨0,by simp⟩
    obtain ⟨d,r⟩ := ih (by omega)
    rw [nextBias,lag,r]
    split
    · exact ⟨d,by simp⟩
    obtain ⟨m,g⟩ := Nat.pow_dvd_pow (2:Nat) (by omega : i+2≤j+2)
    exact ⟨d+m,by rw [g,Nat.mul_add,Nat.add_assoc]⟩

theorem rawHead (k : Nat) (v : Word) : c.row (due c k v) (c.tap (k+1))=v.headD true := by
  rw [due,bias,GuardSentinel.anchorGap,←Nat.add_assoc,c.stride,
    adjusted _ _ _ (Nat.lt_succ_self _)]
  cases v with
  | nil => rfl
  | cons b w =>
    rw [body]
    cases b <;> simp [Bool.toNat] <;> omega

theorem guard (k : Nat) (v : Word) :
    c.row (due c k (GuardSentinel.packed v)) (c.tap (k+1))=true ↔ v=[] := by
  rw [rawHead]
  cases v with
  | nil => simp [GuardSentinel.packed,GuardSentinel.guard,GuardFork.encode,GuardFork.blocks]
  | cons b v => exact iff_of_false (show false≠true by decide) (List.cons_ne_nil _ _)

end Rule30.Copper.GuardBeacon
