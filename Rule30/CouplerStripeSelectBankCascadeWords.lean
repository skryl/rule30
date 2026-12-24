import Rule30.CouplerStripeSelectBankCascadeChain
import Rule30.CouplerStripeBankDegreeDial

/-! A single orbit realizes every finite word of outgoing
commands. These are samples on successive first-return paths.
The observation times at different ranks need not be equal. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)

variable {x : Row} {s t n i : Nat}

def issued (x : Row) (s t n : Nat) := command x s (t+4) n

def toggle (x : Row) (s t n : Nat) := command x s t n ^^ issued x s t n

theorem enough (h : Loaded x s) (l : settledAt x s n≤t) (r : i≤n) :
    settledAt x s i≤t := Nat.le_trans (increasing h r) l

theorem complement (h : Loaded x s) (l : settledAt x s n≤t) :
    issued x s (t+interval n) n=(!issued x s t n) := by
  rw [issued,issued,show t+interval n+4=t+4+interval n by omega,opposite h (by omega)]

theorem lower (h : Loaded x s) (l : settledAt x s n≤t) (r : i<n) :
    issued x s (t+interval n) i=issued x s t i := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    have g := enough h l (Nat.le_succ n)
    rw [double,←Nat.add_assoc]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with e|u
    · subst i
      rw [complement h (by omega),complement h g,Bool.not_not]
    rw [ih (by omega) u,ih g u]

def pick (x : Row) (s t : Nat) (w : Word) : Nat → Nat
  | 0 => t
  | n+1 =>
    let u := pick x s t w n
    if issued x s u n=w n then u else u+interval n

theorem bound (x : Row) (s t : Nat) (w : Word) (n : Nat) :
    t≤pick x s t w n ∧ pick x s t w n<t+interval n ∧ pick x s t w n%4=t%4 := by
  induction n with
  | zero =>
    rw [pick,show interval 0=4 by rfl]
    omega
  | succ n ih =>
    have a : interval n%4=0 := by
      unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span
      omega
    rw [pick,double]
    split <;> omega

theorem chosen (h : Loaded x s) (l : settledAt x s n≤t) (w : Word) (a : i<n) :
    issued x s (pick x s t w n) i=w i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have g := enough h l (Nat.le_succ n)
    have k := Nat.le_trans g (bound x s t w n).1
    rw [pick]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with r|r
    · subst i
      split
      · assumption
      rename_i u
      rw [complement h k]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ u
    split
    · exact ih g r
    rw [lower h k r,ih g r]

end Rule30.WriteChain.Select.Bank.Cascade
