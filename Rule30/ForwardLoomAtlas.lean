import Rule30.ForwardLoomBraidScanPatch
import Rule30.Cascade

/-! Read the raw input once. After the first two consecutive outputs,
leave enough turns between scans to restore every earlier output on
its eastbound ray. The schedule does not depend on any data bit. -/
namespace Rule30.ForwardLoom.Atlas
open Braid.Scan

def depth (k : Nat) := 30+24*k
def period (k : Nat) := 2^(depth k)
def waits (k : Nat) := 2^(29+24*k)-2
def gap : Nat → Nat
  | 0 => 1
  | k+1 => 4+2*waits (k+1)
def pick : Nat → Nat
  | 0 => 0
  | i+1 => pick i+gap (pick i)

theorem positive (k : Nat) : 0<gap k := by cases k <;> rw [gap] <;> omega

theorem repeatGap {k : Nat} (h : 0<k) : gap k=period k := by
  have g : 2≤2^(29+24*k) := Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤29+24*k by omega)
  rw [period,depth,show 30+24*k=29+24*k+1 by omega,Nat.pow_succ]
  cases k with
  | zero => omega
  | succ k => rw [gap,waits];omega

theorem later {i n : Nat} (l : i<n) : pick i<pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := positive (pick n)
    rw [pick]
    by_cases e : i=n
    · subst i;omega
    have := ih (by omega)
    omega

theorem ordered {i n : Nat} (l : i≤n) : pick i≤pick n := by
  rcases Nat.eq_or_lt_of_le l with e|g
  · rw [e];omega
  exact Nat.le_of_lt (later g)

def loc : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 =>
    let p := loc k
    if p.2+1<gap (pick p.1) then (p.1,p.2+1) else (p.1+1,0)

theorem during {i m : Nat} (h : loc (pick i)=(i,0)) (g : m<gap (pick i)) :
    loc (pick i+m)=(i,m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [←Nat.add_assoc,loc,ih (by omega)]
    exact if_pos g

theorem opening (i : Nat) : loc (pick i)=(i,0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u := positive (pick i)
    rw [pick,show pick i+gap (pick i)=pick i+(gap (pick i)-1)+1 by omega,
      loc,during ih (by omega)]
    exact if_neg (show ¬gap (pick i)-1+1<gap (pick i) by omega)

end Rule30.ForwardLoom.Atlas
