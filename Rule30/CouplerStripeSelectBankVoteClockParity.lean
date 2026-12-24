import Rule30.CouplerStripeSelectBankVoteClockBins

/-! Every other suffix return leaves the lower word in the
initial class. No external phase count is used by the detector. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem after {odd : Bool} {w : Nat} (h : Member odd w) :
    Member (!odd) (Select.evolve w 1024) := by
  have e := h.1
  rw [Nat.shiftRight_eq_div_pow,show 2^10=1024 by decide] at e
  have u := swap odd ⟨w%1024,by omega⟩ h.2
  dsimp only at u
  rw [←e,Nat.div_add_mod] at u
  exact u

theorem even (p q : Bool) (k : Nat) :
    Member false (Select.evolve (wide p q false) (2048*k)) := by
  induction k with
  | zero => exact init p q
  | succ k ih =>
    rw [show 2048*(k+1)=2048*k+1024+1024 by omega,Select.add,Select.add]
    exact after (after ih)

theorem odd (p q : Bool) (k : Nat) :
    Member true (Select.evolve (wide p q false) (2048*k+1024)) := by
  rw [Select.add]
  exact after (even p q k)

def lowMark (x : Row) := ∃k : Fin 1024,
  Select.Match x (-6) k.val 10 ∧ (mask false).testBit k.val=true

variable {x : Row} {a : Bool} {w : Nat}

theorem classify (h : Member a w) (g : Select.Match x (-6) w 10) :
    lowMark x ↔ a=false := by
  let k : Fin 1024 := ⟨w%1024,by omega⟩
  have u : Select.Match x (-6) k.val 10 := by
    intro i l
    change x _=(w%(2^10)).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,g i l]
  constructor
  · rintro ⟨j,b,c⟩
    have eq : j.val=k.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases l : i<10
      · exact (b i l).symm.trans (u i l)
      have m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤i)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt m),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k.isLt m)]
    rw [eq] at c
    cases a
    · rfl
    rw [separate k h.2] at c
    contradiction
  intro e
  subst a
  exact ⟨k,u,h.2⟩

end Rule30.WriteChain.Select.Bank.Vote.Clock
