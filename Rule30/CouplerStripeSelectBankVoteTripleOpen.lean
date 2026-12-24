import Rule30.CouplerStripeSelectBankVoteTripleMark
import Rule30.CouplerStripeSelectBankVoteTripleRestore

/-! A short marked scan places the gate result on ray −5
and waits exactly one tick. The operating three cells and the
000001 suffix are then all present. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem checked (c a b : Bool) :
    (Select.evolve (call c a b) 6).testBit 2=(!b) ∧
    (Select.evolve (call c a b) 6).testBit 3=true ∧
    Select.evolve (call c a b) 7%512=code c a b false false := by
  decide +revert +kernel

variable {x : Row} {c a b : Bool} {s : Nat}

theorem precursor (g : Packed x (call c a b)) :
    right x 6 (-5)=(!b) ∧ right x 6 (-4)=true := by
  have e := move g 6
  obtain ⟨u,v,_⟩ := checked c a b
  exact ⟨(e 2).trans u,(e 3).trans v⟩

theorem opened (g : Packed x (call c a b)) :
    Port (right x 7) (-5) c a b := by
  intro i l
  change right x 7 (-7+↑i)=_
  rw [move g,←(checked c a b).2.2,show 512=2^9 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem entry (g : Packed (right x s) (call c a b)) :
    Port (right x (s+7)) (-5) c a b := by
  rw [Switch.Register.add]
  exact opened g

theorem first (g : Packed (right x s) (call c a b)) :
    Flow.First x (-5) (s+6) 1 := by
  refine ⟨?_,?_⟩
  · intro u l
    rw [show u=0 by omega,Nat.add_zero,Switch.Register.add]
    exact (precursor g).2
  exact (pins (entry g)).2

theorem next (g : Packed (right x s) (call c a b)) :
    Flow.First x (-6) (s+8) (2*b.toNat) := second (entry g)

end Rule30.WriteChain.Select.Bank.Vote.Triple
