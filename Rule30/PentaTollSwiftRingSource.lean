import Rule30.PentaTollSwiftRingResult
import Rule30.TwoCM

/-! A concrete halting predicate detected solely by pulse spacing.
The input supplies the two zero tests independently. This is a
fixed five-instruction table with a finite quotient on its inputs. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Two.CM (Terminates)
set_option Elab.async false

/-- At PC 0 test X. At PC 1 or 4 test Y. Fall out of the table
exactly when one test succeeds. PCs 2 and 3 loop forever. -/
def test : Two.CM.Table := [.decX 4,.decY 5,.incX,.decX 2,.decY 2]

private theorem advance {i x y : Nat} (l : i<test.length) :
    Terminates test ⟨i,x,y⟩ ↔ Terminates test (Two.CM.next test ⟨i,x,y⟩) := by
  constructor
  · intro h
    cases h with
    | stop b => exact False.elim (Nat.not_le_of_lt l b)
    | go _ t => exact t
  exact .go l

theorem loop (x y : Nat) : ¬Terminates test ⟨2,x,y⟩ := by
  have never (n : Nat) : ¬Two.CM.finished test
      (iterateSource (Two.CM.next test) ⟨2,x,y⟩ n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => change ¬5≤2;decide
      | 1 => change ¬5≤3;decide
      | n+2 => exact ih n (by omega)
  rw [←Two.CM.partialRun]
  exact fun ⟨n,h⟩ => never n h

theorem source (x y : Nat) :
    Terminates test ⟨0,x,y⟩ ↔ decide (0<x) ≠ decide (0<y) := by
  rw [advance (by decide)]
  cases x with
  | zero =>
    change Terminates test ⟨1,0,y⟩ ↔ _
    rw [advance (by decide)]
    cases y with
    | zero => exact iff_of_false (loop 0 0) (by decide)
    | succ y => exact iff_of_true (.stop (by change 5≤5;decide)) (by simp)
  | succ x =>
    change Terminates test ⟨4,x,y⟩ ↔ _
    rw [advance (by decide)]
    cases y with
    | zero => exact iff_of_true (.stop (by change 5≤5;decide)) (by simp)
    | succ y => exact iff_of_false (loop x y) (by simp)

theorem halting (east : Period) (x y : Nat) :
    let z := (board east).row (word (decide (0<x)) (decide (0<y)))
    ((∃t,report z t) ↔ Terminates test ⟨0,x,y⟩) ∧
    ((∀n,∃t,n≤t ∧ report z t) ↔ Terminates test ⟨0,x,y⟩) := by
  rw [source]
  exact (installed east _ _).accepts

end Rule30.Penta.Toll.Swift.Ring
