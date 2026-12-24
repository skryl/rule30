import Rule30.CouplerStripeSelectBankVoteForkWrite

/-! The first six cells are blank at every selection point.
The written bit is high exactly when the scan sees the marker at
depth seven. In that case it reads and flips depth nine. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Carrier (ray)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {c : Bool} {n : Nat}

theorem near (h : Ready x true) (n : Nat) : Depth.Scan (right x (ask n)) true 4 true := by
  have r := history h n
  apply Triple.depth (atAsk h n)
  refine ⟨by decide,r.received,?_,by intro e;omega⟩
  intro i l g
  apply r.blank _ _ g
  change -7<i at l
  omega

theorem flip (h : Ready x true) (n : Nat) :
    Depth.data (Depth.done (right x (ask n)) 4 true) 4=
      (!Depth.data (right x (ask n)) 4) := by
  have y := Depth.corrected (near h n) (Depth.eastern (Triple.through (atAsk h n)))
    (Or.inr (Or.inl rfl))
  rw [Bool.xor_true] at y
  exact y

theorem selected (h : Ready x c) (n : Nat) :
    Depth.Scan (right x (ask n)) true 4 true ↔ ray (right x (turn n)) 7 7=true := by
  have r := history h n
  rw [r.pulse]
  constructor
  · intro e
    exact r.received.symm.trans e.address.mark
  intro e
  subst c
  exact near h n

theorem beyond (h : Ready x false) {k : Nat} {a : Bool}
    (v : Depth.Gap (right x (ask n)) k a) : Depth.spot k a< -7 := by
  have r := history h n
  have z := v.mark
  have y := v.size
  have u := Depth.nearSpot k a
  by_cases e : Depth.spot k a= -7
  · rw [e,r.received] at z
    contradiction
  by_cases q : Depth.spot k a< -7
  · exact q
  rw [r.blank _ (by omega) (by omega)] at z
  contradiction

end Rule30.WriteChain.Select.Bank.Vote.Fork
