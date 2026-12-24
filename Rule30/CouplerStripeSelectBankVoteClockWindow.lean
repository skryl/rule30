import Rule30.CouplerStripeSelectBankVoteClockParity

/-! Six initially blank cells complete the phase test.
The rest of the western half-line can hold arbitrary data. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def Prepared (x : Row) (p q r : Bool) : Prop :=
  Loaded x true p q r ∧ ∀i : Int,-6≤i → i<0 → x i=false

variable {x : Row} {p q r : Bool}

theorem seedReady (p q r : Bool) : Prepared (seed p q r) p q r := by
  refine ⟨launch p q r,?_⟩
  intro i _ l
  rw [seed,if_neg (by omega)]

theorem initial (h : Prepared x p q r) (n : Nat) :
    Select.Match x (-6) (wide p q r) n := by
  intro i _
  rw [wide,Nat.testBit_shiftLeft]
  by_cases e : 6≤i
  · rw [decide_eq_true e,Bool.true_and,show (-6:Int)+↑i=↑(i-6:Nat) by omega,h.1]
  rw [decide_eq_false e,Bool.false_and,h.2 _ (by omega) (by omega)]

theorem window (h : Prepared x p q r) (t : Nat) :
    Select.Match (right x t) (-6) (Select.evolve (wide p q r) t) 10 := by
  intro i l
  exact Select.sound (initial h (10+2*t)) t i (by omega)

theorem twoWays (h : Prepared x p q false) (t : Nat) (l : t%1024=0) :
    lowMark (right x t) ↔ t%2048=0 := by
  let k := t/2048
  obtain a|a : t=2048*k ∨ t=2048*k+1024 := by unfold k;omega
  · rw [a,classify (even p q k) (window h _)]
    exact ⟨fun _ => by omega,fun _ => rfl⟩
  rw [a,classify (odd p q k) (window h _)]
  exact iff_of_false (by decide) (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Clock
