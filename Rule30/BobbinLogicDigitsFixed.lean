import Rule30.BobbinLogicDigitsClock
import Rule30.DoubleRelayBobbinTrackFixed
import Rule30.TwoCM

/-! Specialization to the existing eight-phase universal table. The
budget counts binary tag commands. Each budget gives a different
initial five-rule tape, including on the same CM2 instance. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def cmWord (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.input (Two.CM.program p) (Two.CM.start p s)

def cmInput (p : Two.CM.Table) (s : Two.CM.State) (k : Nat) :=
  input Fixed.source k (cmWord p s)

theorem fixed (w : Word) (k j : Nat) (e : j ≤ k) :
    let x := input Fixed.source k w
    let d := date Fixed.source k w
    d j < d (j+1) ∧
    ∀ v : Word, (∃ u, (read x (d j)).ones = image v u) ↔ v = line Fixed.source w j :=
  ⟨strict _ _ _ _ e,faithful _ _ _ _ e⟩

theorem cmBounded (p : Two.CM.Table) (s : Two.CM.State) (k : Nat) :
    (∃ i, line source (cmInput p s k) i = []) ↔
      ∃ j ≤ k, line Fixed.source (cmWord p s) j = [] :=
  bounded _ _ _

/-- The existential quantifier ranges over *installations*. This does
not turn the compiler into an unbounded simulation on one input. -/
theorem cmBudgets (p : Two.CM.Table) (s : Two.CM.State) :
    (∃ k i, line source (cmInput p s k) i = []) ↔ Two.CM.Terminates p s :=
  (budgets Fixed.source (cmWord p s)).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem allGrow (p : Two.CM.Table) (s : Two.CM.State) (h : ¬Two.CM.Terminates p s)
    (k i : Nat) :
    (Spool.tape (cmInput p s k) (110*(k+1)+3*i)).ones.length = 1+i := by
  apply growth
  intro e
  exact h ((cmBudgets p s).mp ⟨k, (cmBounded p s k).mpr ⟨k,Nat.le_refl _,e⟩⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
