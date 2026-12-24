import Rule30.CouplerStripeBankClockLoad
import Rule30.CouplerStripeQuartetResult

/-! A shared phase encoding also initializes the downstream memory controller. Each of its lower words is available at the physical taps from tick zero. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem installedAt (n : Nat) (w : Word) : installed (encode n w) 0 n w (w n) := by
  rw [installed,show ray (encode n w) 0=encode n w by funext j;simp [ray,Rule30.run]]
  have a := (placed n w).1
  have b := congruent n w
  refine ⟨?_,assigned n w n (Nat.le_refl n),?_⟩
  · exact Relay.same (b.trans (Relay.congruent 0 n w).symm)
      (by omega : ready seed n≤date n w) (enough 0 n w)
      (fun i l => (assigned n w i (by omega)).trans (loaded 0 n w i l).symm)
  have q := clock defect n
  have f : Quartet.Source seed (ready seed n+span n+1) (tap n) (span n) :=
    Quartet.start (fun _ l => q.guard l) q.flip
  exact f.stays a

theorem allAt (n : Nat) : Degree.loadedRow (encode n) 0 n := installedAt n

theorem allAfter (n t : Nat) (z : Word) :
    ∃w : Word,∀i : Nat,i≤n → ray (encode n w) t (tap i)=z i := by
  refine ⟨Degree.initial 0 t z (n+1),?_⟩
  intro i l
  have q := Degree.live (allAt n) t z i l
  rw [Nat.zero_add] at q
  exact q

theorem uniformTiming (n m : Nat) (w : Word) :
    ready (encode n w) m=ready seed m ∧ fromTime (encode n w) 0 m=ready seed m := by
  refine ⟨commonStart (congruent n w) m,?_⟩
  rw [fromTime,Nat.mul_zero,Nat.zero_add,Strip.Head.Train.Compare.Order.Bridge.Bank.later,
    show ray (encode n w) 0=encode n w by funext j;simp [ray,Rule30.run]]
  exact commonStart (congruent n w) m

end Rule30.WriteChain.Bank.ClockLoad
