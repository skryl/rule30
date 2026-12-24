import Rule30.CouplerStripeBankGateProgram

/-! The packed comparisons give recurrence on the entire half-line and synchronous literal gates. Each period has both polarities of the last answer. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Clock (Returns)

structure Stable (x : Row) (q r s : Bool) : Prop where
  cycle : Returns x 214124 310000 32
  half : Returns x 214123 310000 16
  first : ray x 310000 30=q
  second : ray x 310000 118=(!q || r)
  before : ray x 310000 214124=(!answer q r s)
  after : ray x 310016 214124=answer q r s

variable {q r s : Bool} {x : Row} {v : Nat}

theorem stable (h : tail x) (a : holds x 310000 v) (g : test q r s v=true) :
    Stable x q r s := by
  have b := advance h a (by decide) 4
  have c := advance h a (by decide) 8
  simp only [test,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨⟨ret,half⟩,l⟩,m⟩,p⟩,z⟩ := g
  rw [ret] at c
  have cycle : Returns x 214124 310000 32 := by
    intro i k
    by_cases e : i=214124
    · subst i
      exact (read c).trans (read a).symm
    exact shared h h c a rfl (by decide) i (by omega)
  exact ⟨cycle,shared h h b a half (by decide),
    (a 29 (by decide)).symm.trans l,(a 117 (by decide)).symm.trans m,
    (read a).trans p,(read b).trans z⟩

theorem setup (e : computedPair q r=true) :
    (∀s,Stable (pins q r s) q r s) ∧
    Agree 214123 (ray (pins q r false) 310000) (ray (pins q r true) 310000) := by
  have b (z : Bool) := advance (west q r z) (load q r z) (by decide) 77500
  simp only [computedPair,pair,Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨?_,shared (west _ _ _) (west _ _ _) (b false) (b true) e.2 rfl⟩
  intro z
  cases z
  · exact stable (west _ _ _) (b false) e.1.1
  exact stable (west _ _ _) (b true) e.1.2

theorem output (h : Stable x q r s) (k : Nat) :
    ray x (310016+32*k) 30=q ∧ ray x (310016+32*k) 118=(!q || r) ∧
    ray x (310016+32*k) 214124=answer q r s ∧
    ray x (310000+32*k) 214124=(!answer q r s) := by
  have f := (h.cycle.later (show 310000≤310016 by decide)).times k
  exact ⟨(f _ (by decide)).trans ((h.half _ (by decide)).trans h.first),
    (f _ (by decide)).trans ((h.half _ (by decide)).trans h.second),
    (f _ (by decide)).trans h.after,((h.cycle.times k) _ (by decide)).trans h.before⟩

end Rule30.WriteChain.Bank.Gate
