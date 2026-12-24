import Rule30.CouplerStripeSelectBankVoteRiseInput

/-! Each selected launch is already a far decision
of the physical selector. Its slot is unique. An arbitrary
finite patch beginning at the slot preserves that launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def pulse (m : Nat) := Depth.period (m+4)

def At (m k : Nat) (a : Bool) := 8≤k ∧ Depth.Gap (Depth.field true (m+4)) k a

theorem twice (m : Nat) : pulse (m+1)=pulse m+pulse m := by
  rw [pulse,pulse,Pivot.period,Pivot.period,Nat.pow_succ]
  omega

theorem tagged (m : Nat) : Pivot.ask (2*Pivot.index m 0+1)=pulse m := by
  rw [Pivot.day,Depth.date,Nat.mul_zero,Nat.add_zero]
  rfl

variable {x : Row} {m k n j : Nat} {a b : Bool}

theorem atPulse (h : Pivot.Enabled x) (m : Nat) :
    ∃k a,8≤k ∧ Flow.Link x (pulse m) k true a := by
  have f := (Pivot.alternate h (Pivot.index m 0)).far
  rw [tagged] at f
  exact f

theorem existsAt (m : Nat) : ∃k a,At m k a := by
  obtain ⟨k,a,u,g⟩ := atPulse Pivot.original m
  exact ⟨k,a,u,g.scan.address⟩

theorem unique (h : At m k a) (f : At m j b) : k=j ∧ a=b := by
  exact Depth.timeUnique (Depth.localScan h.2 (fun _ _ => rfl))
    (Depth.localScan f.2 (fun _ _ => rfl))

theorem lifted (h : At m k a) (f : Patch x k n) :
    Flow.Link x (pulse m) k true a := by
  have z := input h.1 f
  have s := Depth.localScan h.2 ((Flow.outside f).after (pulse m))
  have u := Pivot.atAsk z.state (2*Pivot.index m 0+1)
  rw [tagged] at u
  exact Pivot.link z.state z.edge (Pivot.east u) (by have := h.1;omega) s

structure Sent (x : Row) (m k : Nat) (a : Bool) : Prop where
  scan : Flow.Link x (pulse m) k true a
  pair : Pivot.Pair x (Pivot.index m 0)
  after : start (pulse m) k a<follow x (pulse m) k a
  before : follow x (pulse m) k a<pulse (m+1)
  computed : second x (pulse m) k a=
    (secondary x (start (pulse m) k a) k ^^ first x (pulse m) k a)

theorem sent (h : At m k a) (f : Patch x k n) : Sent x m k a := by
  have z := input h.1 f
  have s := lifted h f
  have u := Pivot.atAsk z.state (2*Pivot.index m 0+1)
  rw [tagged] at u
  have e := finished s (Pivot.east u) h.1 (budget h.2)
  rw [←twice] at e
  refine ⟨s,Pivot.alternate z _,e.1,e.2,?_⟩
  have w := s.chain.handoff 0
  rw [Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero] at w
  exact w

end Rule30.WriteChain.Select.Bank.Vote.Rise
