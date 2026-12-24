import Rule30.CouplerStripeSelectBankDispatchDates

/-! An inverse for the complete staggered word at one
trigger. It only uses the preceding assigned bits at each rank. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Projection (correction)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index delay correction

def adjustment (s t i : Nat) (w : Word) :=
  correction s i w (delay s t w i)

def label (s t : Nat) (w : Word) (i : Nat) :=
  w i ^^ adjustment s t i w

def encode (s t : Nat) (v : Word) : Nat → Word
  | 0 => fun _ => false
  | i+1 =>
    let w := encode s t v i
    slot w i (v i ^^ adjustment s t i w)

variable {x : Row} {s t n i : Nat} {w z : Word} {q : Bool}

theorem same (e : ∀j,j<i → w j=z j) (s t : Nat) :
    adjustment s t i w=adjustment s t i z := by
  rw [adjustment,adjustment,delaySame e]
  exact Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.depends e

theorem recover (s t : Nat) (v : Word) (n i : Nat) (l : i<n) :
    label s t (encode s t v n) i=v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    let w := encode s t v n
    let b := v n ^^ adjustment s t n w
    have a : adjustment s t i (slot w n b)=adjustment s t i w :=
      same (fun _ _ => if_pos (by omega)) s t
    change label s t (slot w n b) i=v i
    rw [label,a,slot]
    by_cases e : i<n
    · rw [if_pos e]
      exact ih e
    rw [if_neg e,show i=n by omega]
    exact (show ∀r q : Bool,((r ^^ q) ^^ q)=r by decide) _ _

theorem physical (h : installed x s n w q) (b : 2≤n) (l : interval n≤t) (a : i≤n) :
    Cascade.command x s (s+t) i=(ray x s (tap i) ^^ adjustment s t i w) := by
  rw [Cascade.command,timing h b l a,position h a]
  exact Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.simultaneous h a _

theorem preset (s t n : Nat) (v : Word) (b : 2≤n) (l : interval n≤t)
    (h : installed x s n (encode s t v n) q) :
    (∀i,i<n → Cascade.command x s (s+t) i=v i) ∧
      Cascade.command x s (s+t) n=(q ^^ adjustment s t n (encode s t v n)) := by
  refine ⟨fun i a => ?_,?_⟩
  · rw [physical h b l (Nat.le_of_lt a),Strip.Head.Train.Compare.Order.Bridge.Bank.lower h i a]
    exact recover s t v n i a
  rw [physical h b l (Nat.le_refl n),h.2.1]

end Rule30.WriteChain.Select.Bank.Dispatch
