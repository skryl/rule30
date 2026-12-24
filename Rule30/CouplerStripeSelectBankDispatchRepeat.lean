import Rule30.CouplerStripeSelectBankDispatchDates

/-! The entire programmed prefix already repeats from the
chosen pulse. No settling delay proportional to the tap address
is needed after installation. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap invert)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Rail (tracking)
attribute [local irreducible] Carrier.ray Cascade.index

variable {x : Row} {s t n i : Nat} {w : Word} {q : Bool}

theorem repeats (h : installed x s i w q) (b : Cascade.Loaded x s)
    (l : s+interval i≤t) :
    Cascade.first x s i (t+interval i)=Cascade.first x s i t+interval i := by
  have g : Quartet.Source x s (tap i) (interval i) := (Quartet.installedEngine h).source
  have z : tracking x s (tap i) (interval i) true :=
    fun u a => ⟨(invert h u a).2,(invert h u a).1.trans (Bool.xor_true _).symm⟩
  apply Cascade.unique (Cascade.earliest b _ _)
  refine Cascade.shifted ?_ (Cascade.earliest b _ _)
  intro u a
  have k := Relay.align g (w:=u-1) (by omega) z
  have y := Relay.marker (x:=x) (j:=tap i) (u:=u-1)
  rw [show u-1+1=u by omega] at y
  rw [position h (Nat.le_refl _),Cascade.actual g (by omega),Cascade.actual g (by omega),
    show u+interval i=u-1+interval i+1 by omega,←Relay.marker,k,y]

theorem shift (h : installed x s n w q) (b : 2≤n) (a : i≤n) (l : s+interval i≤t) :
    Cascade.leave x s (t+interval i) i=Cascade.leave x s t i+interval i := by
  have f := loaded h b
  induction i generalizing t with
  | zero => exact repeats (slice h a) f l
  | succ i ih =>
    have d : interval i≤interval (i+1) := before (Nat.le_succ i)
    have y : Cascade.leave x s (t+interval (i+1)) i=Cascade.leave x s t i+interval (i+1) := by
      rw [Cascade.double,←Nat.add_assoc,ih (by omega) (by omega),ih (by omega) (by omega),
        Nat.add_assoc]
    rw [Cascade.leave,Cascade.leave,y,
      show Cascade.leave x s t i+interval (i+1)+2+Cascade.flight x s i=
        Cascade.leave x s t i+2+Cascade.flight x s i+interval (i+1) by omega]
    exact repeats (slice h a) f (by have z := Cascade.late f t i;omega)

theorem opposite (h : installed x s n w q) (b : 2≤n) (a : i≤n) (l : s+interval i≤t) :
    Cascade.command x s (t+interval i) i=(!Cascade.command x s t i) := by
  have k := Cascade.late (loaded h b) t i
  rw [Cascade.command,Cascade.command,shift h b a l,position h a]
  exact (invert (slice h a) _ (by omega)).1

end Rule30.WriteChain.Select.Bank.Dispatch
