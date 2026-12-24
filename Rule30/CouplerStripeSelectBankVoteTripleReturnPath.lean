import Rule30.CouplerStripeSelectBankVoteTripleReceive

/-! At the next launch three individual cells carry the two
controls and the actual Toffoli target in specified polarities.
Changing the target with its strict eastern suffix fixed changes
the following input at the same slot. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

def post (x : Row) (s : Nat) (b : Bool) := right x (s+7+Steps b)

variable {x : Row} {c a b : Bool} {s : Nat}

theorem linked (g : Packed (right x s) (call c a b)) :
    let y := post x s b
    Cells (right x (s+4096)) (y (-7) ^^ !y (-6)) (y (-6) ^^ !y (-5)) (y (-5)) := by
  have u : Cells (post x s b) (target c a b) a b := by
    rw [post,Switch.Register.add]
    exact restored (entry g)
  dsimp only
  rw [u.1,u.2.1,u.2.2]
  exact receive g

theorem retained (g : Packed (right x s) (call c a b)) :
    Depth.Carries (post x s b) 3 (4096-(7+Steps b)) (!a) := by
  apply Depth.retain
  have v : Steps b≤4 := by cases b <;> decide
  have q : right (post x s b) (4096-(7+Steps b))=right x (s+4096) := by
    rw [post,←Switch.Register.add,show s+7+Steps b+(4096-(7+Steps b))=s+4096 by omega]
  have u : Cells (post x s b) (target c a b) a b := by
    rw [post,Switch.Register.add]
    exact restored (entry g)
  rw [q]
  change right x (s+4096) (-7)=(post x s b (-7) ^^ !a)
  rw [u.1]
  exact (receive g).1

theorem reused (g : Packed (right x s) (call c true true)) :
    Depth.Scan (right x (s+4096)) true 3 true ∧
    Depth.data (right x (s+4096)) 3=post x s true (-7) ∧
    Depth.data (Depth.done (right x (s+4096)) 3 true) 3=c := by
  obtain ⟨u,v,w⟩ := active (delivered g) rfl rfl
  refine ⟨u,?_,w⟩
  rw [v,post,Switch.Register.add x (s+7) (Steps true)]
  exact (restored (entry g)).1.symm

end Rule30.WriteChain.Select.Bank.Vote.Triple
