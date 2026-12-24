import Rule30.CouplerStripeSelectBankVoteRiseBranch

/-! A doubled launch can use the same slot once.
The first answer then feeds the new read in a fixed polarity,
and the marker switches from odd to even. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Repeat (x : Row) (m k : Nat) (p : Bool) : Prop where
  odd : Sent x m k true
  even : Sent x (m+1) k false
  reuses : Depth.data (right x (pulse (m+1))) k=(first x (pulse m) k true ^^ p)
  writes : first x (pulse (m+1)) k false=(!(first x (pulse m) k true ^^ p))
  path : Depth.Carries (right x (start (pulse m) k true)) k
    (pulse (m+1)-start (pulse m) k true) p

variable {m k : Nat}

theorem retained (h : At m k true) (f : At (m+1) k false) :
    ∃p,∀x n,Patch x k n → Repeat x m k p := by
  let s := start (pulse m) k true
  let t := pulse (m+1)
  let p := primary (Depth.base true) s k ^^ primary (Depth.base true) t k
  have d := sent h (original k 0)
  have w : s<t := Nat.lt_trans d.after d.before
  have e : s+(t-s)=t := Nat.add_sub_of_le (Nat.le_of_lt w)
  have r : Depth.Carries (right (Depth.base true) s) k (t-s) p := by
    apply Depth.retain
    rw [←Switch.Register.add,e]
    exact (show ∀b c : Bool,c=(b ^^ (b ^^ c)) by decide) _ _
  refine ⟨p,?_⟩
  intro x n g
  have y := sent f g
  have a : Depth.Carries (right x s) k (t-s) p := by
    intro z u
    exact r z (fun i l => (u i l).trans ((Flow.outside g).after s i l))
  have b := a (right x s) (fun _ _ => rfl)
  rw [←Switch.Register.add,e] at b
  have v : Depth.data (right x t) k=(first x (pulse m) k true ^^ p) := by
    rw [readFirst]
    exact b
  refine ⟨sent h g,y,v,?_,a⟩
  have l := y.scan.reply
  change first x t k false=(Depth.data (right x t) k ^^ true) at l
  rw [v,Bool.xor_true] at l
  exact l

end Rule30.WriteChain.Select.Bank.Vote.Rise
