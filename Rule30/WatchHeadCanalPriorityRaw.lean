import Rule30.WatchHeadCanalPriorityIssued

/-! The stored one does not have a fixed physical polarity. The
same generated tap can hold different bits at its write and read.
These are literal cells in the unmodified trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
open Watched.Control.Motion.Vault (Ray.walk)

private theorem reduced (c : Fast.Clock) (r : Nat) :
    c.row r (c.tap 10)=c.row (r%2048) (c.tap 10) := by
  have e (s k : Nat) : c.row (s+2048*k) (c.tap 10)=c.row s (c.tap 10) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ((c.front _ 11).2 _ (c.decrease 10)).trans ih
  have f := e (r%2048) (r/2048)
  rwa [Nat.mod_add_div] at f

private def raw (a b : Bool) (r : Nat) :=
  (Ray.walk (fuel (tape a b)) (2*(r%2048))).testBit (position a b-1)

set_option Elab.async false
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem values : ∀ a b : Bool, (a=true ∨ b=true) →
    raw a b (birth a)=(a && !b) ∧ raw a b (total a b)=(a && b) := by decide +kernel

variable (n : Nat) (a b : Bool)

private theorem cell (r : Nat) :
    run (board n a b) (2*r) (channel n a b+↑(2*r:Nat))=raw a b r := by
  let c := sender n a b
  have h : c.tap 10=channel n a b := focus n a b
  rw [←h]
  change c.row r (c.tap 10)=_
  rw [reduced,h]
  have p : 1≤position a b := by cases a <;> cases b <;> decide
  have g : Fast.Top (board n a b) (site n+1) (fuel (tape a b)) := upper _ _ _
  rw [show channel n a b=site n+1+↑(position a b-1:Nat) by unfold channel;omega]
  exact g.run (2*(r%2048)) (position a b-1)

theorem literal (q : a=true ∨ b=true) :
    run (board n a b) (2*birth a) (channel n a b+↑(2*birth a:Nat))=(a && !b) ∧
    run (board n a b) (2*total a b) (channel n a b+↑(2*total a b:Nat))=(a && b) := by
  rw [cell,cell]
  exact values a b q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
