import Rule30.CouplerStripeSelectMailboxSendPatch

/-! The gate still copies while a register is waiting. Two settings with the same result agree throughout an expanding region, including the entire eventual history of each fixed ray. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed displacement)
open Rule30.WriteChain.Bank.Degree (Word)

namespace Send

variable {m n : Nat} {w : Word} {c a b : Bool}

theorem through (m n : Nat) (w : Word) (c a b : Bool) (t : Nat) (i : Int)
    (l : front (slot m)≤i) :
    right (build m n w c a b) t (offset n+i)=right (src (slot m) c a b) t i := by
  induction t generalizing i with
  | zero =>
    rw [Switch.Register.start,Switch.Register.start]
    exact copy _ _ _ _ _ _ _ l
  | succ t ih =>
    rw [Switch.Register.advance,Switch.Register.advance,Int.add_assoc,Int.add_assoc,
      ih _ l,ih _ (by omega),ih _ (by omega)]

theorem above (m n : Nat) (w : Word) (c a b : Bool) (t : Nat) (i : Int)
    (l : front (slot m)+2*↑t<i) :
    ray (build m n w c a b) t (offset n+i)=ray (Logic.seed a b) t i := by
  have e := through m n w c a b t (i-2*↑t) (by omega)
  rw [Switch.Register.west,Switch.Register.west,Int.add_assoc,Int.sub_add_cancel] at e
  exact e.trans (ahead (single _ _) a b t i l)

theorem common (m n : Nat) (w : Word) (c a b : Bool) (t : Nat) :
    Agree (offset n+Logic.edge t) (ray (build m n w c a b) t)
      (ray (build m n w c false (Logic.q a b)) t) := by
  induction t with
  | zero =>
    intro i l
    unfold Logic.edge at l
    have r := (fixed m n w c a b i (by omega) (by omega)).trans
      (fixed m n w c false (Logic.q a b) i (by omega) (by omega)).symm
    simpa [ray,Rule30.run] using r
  | succ t ih =>
    intro i l
    by_cases h : i≤offset n+Logic.edge t
    · have g := ih.after 1 i h
      rw [←Carrier.add,←Carrier.add] at g
      exact g
    have d : front (slot m)+2*↑(t+1:Nat)<i-offset n := by
      unfold Logic.edge at h;unfold front;omega
    rw [show i=offset n+(i-offset n) by omega,above _ _ _ _ _ _ _ _ d,
      above _ _ _ _ _ _ _ _ d]
    exact Logic.interior _ _ _ _ (by omega)

theorem priorCopies (m n : Nat) (w : Word) (c a b : Bool) (r : Nat) (i : Fin 13)
    (l : 3384+4*r<whenAt m) :
    let x := build m n w c a b
    let j := offset n+↑(Logic.port i.val)
    ray x (3384+4*r) j=true ∧ ray x (3384+4*r+1) j=(!Logic.value (Logic.q a b) r) := by
  have h := Logic.limits i
  unfold whenAt date scan at l
  dsimp only
  rw [above _ _ _ _ _ _ _ _ (by unfold front;omega),
    above _ _ _ _ _ _ _ _ (by unfold front;omega)]
  exact (Logic.distributed a b r i).2.2.2

end Send

end Rule30.WriteChain.Select.Mailbox
