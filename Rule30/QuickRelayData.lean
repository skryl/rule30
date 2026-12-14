import Rule30.QuickRelayRun

/-!
Finite checks for two distant relays. Each of the three recorded
values has a possible intervention. The ordinary orbit uses the
bit already present. The eight receipt dates are pairwise distinct.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay
open Return (Safe start half)

def seed (v : Bool) := set 0x83d162f5 1 v
def stage (v a : Bool) := set (half (seed v) 168) 54 a
def last (v a b : Bool) := set (half (stage v a) 80) 46 b

def date (v a b : Bool) : Nat :=
  if v then
    if a then (if b then 485 else 749)
    else (if b then 733 else 413)
  else
    if a then (if b then 501 else 437)
    else (if b then 453 else 533)

theorem bounds : ∀ v a b : Bool, 413≤date v a b ∧ date v a b≤749 := by decide

theorem recover : ∀ v a b p q r : Bool, date v a b=date p q r → v=p ∧ a=q ∧ b=r := by
  decide +kernel

def alike (x y phase : Nat) : Nat → Bool
  | 0 => true
  | k+1 => x%2^32==y%2^32 &&
      alike (Watched.tick (clock phase) x) (Watched.tick (clock phase) y) (phase+1) k

theorem alike_bit {x y k n : Nat} (a : alike (half x k) (half y k) (4+k) n=true)
    (j : Nat) (l : k≤j) (u : j<k+n) :
    Agree (half x j) (half y j) 32 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [alike,Bool.and_eq_true] at a
    by_cases e : j=k
    · subst j
      intro i hi
      have s := Agree.truncate (half x k) 32 i hi
      rw [beq_iff_eq.mp a.1] at s
      exact s.trans (Agree.truncate (half y k) 32 i hi).symm
    apply ih (k:=k+1) _ (by omega) (by omega)
    rw [half,half,←Nat.add_assoc]
    exact a.2

theorem compare {x y k n : Nat} (r : Safe x) (s : Safe y)
    (a : alike (half x k) (half y k) (4+k) n=true)
    (j : Nat) (l : k≤j) (u : j<k+n) :
    Same (run (start x) j) (run (start y) j) 32 := by
  rw [drive r,drive s]
  intro i hi
  rw [state,state]
  split
  · rfl
  exact alike_bit a j l u _ (by omega)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem source : ∀ v : Bool,
    Safe (seed v) ∧ test (seed v) (date v v v) v=true ∧
    (half (seed v) 168).testBit 54=v ∧
    alike (half (seed v) 144) (half (seed false) 144) 148 24=true := by decide +kernel

theorem outbound : ∀ v a : Bool,
    Safe (stage v a) ∧ test (stage v a) (date v a a-168) a=true ∧
    (half (stage v a) 80).testBit 46=a ∧
    alike (stage v a) (stage false false) 4 80=true := by decide +kernel

theorem inbound : ∀ v a b : Bool,
    Safe (last v a b) ∧ test (last v a b) (date v a b-248) b=true ∧
    alike (last v a b) (last false false false) 4 32=true := by decide +kernel

end Rule30.Quick.Dispatch.Feed.Relay
