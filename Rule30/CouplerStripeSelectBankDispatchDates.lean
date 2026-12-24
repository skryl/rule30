import Rule30.CouplerStripeSelectBankDispatchScan

/-! Every emission date up to the final loaded tap can be
calculated from strictly lower tap bits. The calculation follows
the same variable waits as the physical first-return paths. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index

def distance (i : Nat) := Cascade.length (tap i) (tap (i+1))

def delay (s t : Nat) (w : Word) : Nat → Nat
  | 0 => next s 0 w t
  | i+1 => next s (i+1) w (delay s t w i+2+distance i)

variable {x : Row} {s t n i : Nat} {w z : Word} {q : Bool}

theorem delaySame (e : ∀j,j<i → w j=z j) (s t : Nat) :
    delay s t w i=delay s t z i := by
  induction i with
  | zero => exact nextSame e _ _
  | succ i ih =>
    rw [delay,delay,ih (fun j l => e _ (by omega)),nextSame e]

theorem before (l : i≤n) : interval i≤interval n :=
  Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) l)

theorem early (h : installed x s n w q) (b : 2≤n) (l : interval i≤t) (a : i≤n) :
    Cascade.leave x s (s+t) i=s+delay s t w i := by
  have f := loaded h b
  induction i with
  | zero =>
    have d := Cascade.launch f (s+t)
    rw [position h (Nat.zero_le n)] at d
    exact Cascade.unique d (first (slice h a) l)
  | succ i ih =>
    have k : i≤n := by omega
    have e := ih (Nat.le_trans (before (Nat.le_succ i)) l) k
    have y := Cascade.late f (s+t) i
    have d := Cascade.after f (s+t) i
    rw [position h a,Cascade.arrive,e,Cascade.flight,position h k,position h a,
      Nat.add_assoc s,Nat.add_assoc s] at d
    have r : interval (i+1)≤delay s t w i+2+distance i := by
      omega
    exact Cascade.unique d (first (slice h a) r)

theorem timing (h : installed x s n w q) (b : 2≤n) (l : interval n≤t) (a : i≤n) :
    Cascade.leave x s (s+t) i=s+delay s t w i :=
  early h b (Nat.le_trans (before a) l) a

end Rule30.WriteChain.Select.Bank.Dispatch
