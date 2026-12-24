import Rule30.CouplerStripeSelectMailboxTape

/-! An observer checks the four rays from −6 through −3 every eight ticks from 41. On the empty row they stay low. The first positive test identifies the first occupied slot. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def alert (x : Row) (k : Nat) := ¬quiet x k ∧ ∀n : Nat,n<k → quiet x n

theorem fire (a b : Bool) {w : Tape} {k : Nat} {v : Data} (g : first w k v) :
    alert (row a b w) k :=
  ⟨hit (launch a b g),fun _ l => before (launch a b g) l⟩

theorem silent (a b : Bool) {w : Tape} (e : ∀j,w j=none) (k : Nat) :
    quiet (row a b w) k := by
  rw [empty _ _ _ e]
  intro i
  rw [Logic.seed,Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.physical,
    Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.tape,if_pos (by omega)]

theorem earliest {w : Tape} {j : Nat} {v : Data} (e : w j=some v) :
    ∃k : Nat,∃u : Data,first w k u := by
  induction j using Nat.strongRecOn generalizing v with
  | ind j ih =>
    by_cases l : ∀n,n<j → w n=none
    · exact ⟨j,v,e,l⟩
    apply Classical.byContradiction
    intro z
    apply l
    intro i r
    cases g : w i with
    | none => rfl
    | some u => exact False.elim (z (ih i r g))

theorem iffFirst (a b : Bool) (w : Tape) (k : Nat) :
    alert (row a b w) k ↔ ∃v : Data, first w k v := by
  constructor
  · intro m
    have u : ∃j : Nat, ∃v : Data,w j=some v := by
      apply Classical.byContradiction
      intro e
      apply m.1
      apply silent
      intro j
      cases g : w j with
      | none => rfl
      | some v => exact False.elim (e ⟨_,_,g⟩)
    obtain ⟨_,_,z⟩ := u
    obtain ⟨n,v,l⟩ := earliest z
    have f := fire a b l
    have r : k=n := by
      rcases Nat.lt_trichotomy k n with h|h|h
      · exact False.elim (m.1 (f.2 _ h))
      · exact h
      exact False.elim (f.1 (m.2 _ h))
    exact ⟨v,r.symm ▸ l⟩
  intro ev
  obtain ⟨v,h⟩ := ev
  exact fire a b h

end Rule30.WriteChain.Select.Mailbox
