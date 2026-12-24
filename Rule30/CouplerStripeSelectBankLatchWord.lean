import Rule30.CouplerStripeSelectBankLatchCycle

/-! At each rank the stored bit is decoded from three
simultaneous adjacent cells. A finite simultaneous word of these
logical bits takes every assignment on the same trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed alignedRow fromTime)
open Cascade (index wake settledAt double)
attribute [local irreducible] Carrier.ray index

def Installed (x : Row) (s : Nat) := ∃n w q,installed x s n w q
def stored (x : Row) (s t i : Nat) := state x (index x s i) t

variable {x : Row} {s t n i : Nat}

theorem live (h : Installed x s) (i : Nat) :
    Response.Live x (wake x s i) (index x s i) (interval i) := by
  obtain ⟨_,_,_,a⟩ := h
  exact Response.live a _

theorem enough (h : Installed x s) (l : settledAt x s n≤t) (r : i≤n) :
    settledAt x s i≤t := by
  obtain ⟨_,_,_,a⟩ := h
  have b := Strip.Head.Train.Compare.Order.Bridge.Bank.settled (alignedRow a) r
  have c : interval i≤interval n :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) r)
  unfold settledAt wake fromTime at l ⊢
  omega

theorem complement (h : Installed x s) (l : settledAt x s n≤t) :
    stored x s (t+interval n) n=(!stored x s t n) :=
  flips (live h n) l

theorem lower (h : Installed x s) (l : settledAt x s n≤t) (r : i<n) :
    stored x s (t+interval n) i=stored x s t i := by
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
    if stored x s u n=w n then u else u+interval n

theorem bound (x : Row) (s t : Nat) (w : Word) (n : Nat) :
    t≤pick x s t w n ∧ pick x s t w n<t+interval n ∧ pick x s t w n%4=t%4 := by
  induction n with
  | zero =>
    rw [pick,show interval 0=4 by rfl]
    omega
  | succ n ih =>
    have a := Cascade.fourth n
    rw [pick,double]
    split <;> omega

theorem chosen (h : Installed x s) (l : settledAt x s n≤t) (w : Word) (a : i<n) :
    stored x s (pick x s t w n) i=w i := by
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

end Rule30.WriteChain.Select.Bank.Latch
