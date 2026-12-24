import Rule30.CouplerStripeBankDegreeTower

/-! One shared orbit supplies every finite word. Take a moving row at a multiple of four. Its entire eastern exterior is blank beyond twice the date, and every later rank has the original address. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def slice (s : Nat) := ray seed s

theorem sameRun (s t : Nat) : ray (slice s) t=ray seed (s+t) := (Carrier.add _ _ _).symm

theorem bare (s : Nat) (j : Int) (l : 2*↑s<j) : slice s j=false := by
  induction s generalizing j with
  | zero =>
    rw [slice,show ray seed 0=seed by funext k;simp [ray,Rule30.run],seed,if_neg (by omega)]
  | succ s ih =>
    rw [slice,Carrier.advance,show ray seed s=slice s by rfl,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]
    rfl

variable {s : Nat}

theorem returns (e : s%4=0) : ray background s=background :=
  (show s=4*(s/4) by omega).symm ▸ Strip.Head.Train.Compare.Order.Bridge.Bank.period (s/4)

theorem seedLike (e : s%4=0) : splitAtOne (slice s) := by
  refine ⟨?_,?_⟩
  · intro j v
    rw [slice,defect.1.after _ _ v,returns e]
  have g := stays defect s
  rw [returns e] at g
  exact g

theorem shared (e : s%4=0) (m : Nat) : rank (slice s) m=tap m := by
  have q := clock defect m
  have a : Clock.Returns (slice s) (↑(tap m)-1) (ready seed m) (span m) := by
    rw [Clock.Returns,sameRun,sameRun,←Nat.add_assoc]
    exact q.prior.later (Nat.le_add_left _ _)
  apply (clock (seedLike e) m).found (lapse m) a
  rw [sameRun,sameRun,←Nat.add_assoc,←Nat.add_assoc]
  have v : ready seed m≤s+ready seed m+span m := by omega
  exact (show ∀a b : Bool,a=(!b) → a≠b by decide) _ _ (q.flip _ v)

theorem commonStart (e : s%4=0) (m : Nat) :
    ready (slice s) m=ready seed m := by
  rw [ready,shared e]
  rfl

end Rule30.WriteChain.Bank.ClockLoad
