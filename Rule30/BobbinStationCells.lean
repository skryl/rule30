import Rule30.BobbinStationHome

/-!
The finite word runs two literal inputs through two separate writes,
a joint NAND and an AND. A second check sets just the two storage
cells on the original 11 run and lets Rule 30 continue.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Remote (fill)
open Fresh (assign)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

def stored (p q : Bool) := advance (word p q) 1088
def changed (p q : Bool) := fill (fill (stored true true) 7609 p) 7065 q
def edit (x : Row) (p q : Bool) := assign (assign x 1081 p) 537 q

private theorem raw : ∀ p q : Bool,
    (advance (word p q) 8).testBit 6529=p ∧
    (advance (word p q) 552).testBit 6529=q ∧
    (stored p q).testBit 7609=p ∧ (stored p q).testBit 7065=q ∧
    (stored p q).testBit 6534=false := by decide +kernel

private theorem real (p q : Bool) :
    (advance (word p q) 5992).testBit 6529=Pair.nand p q ∧
    (advance (word p q) 6256).testBit 6534=(p && q) := by
  cases p <;> cases q <;> decide +kernel

private theorem altered (p q : Bool) :
    (advance (changed p q) 4904).testBit 6529=Pair.nand p q ∧
    (advance (changed p q) 5168).testBit 6534=(p && q) ∧
    alert (advance (changed p q) 5168)=(p && q) := by
  cases p <;> cases q <;> decide +kernel

theorem writes (p q : Bool) :
    let x := row p q
    run x 8 1=p ∧ run x 552 1=q ∧
    run x 1088 1081=p ∧ run x 1088 537=q ∧ run x 1088 6=false ∧
    run x 5992 1=Pair.nand p q ∧ run x 6256 6=(p && q) := by
  obtain ⟨a,b,c,d,e⟩ := raw p q
  obtain ⟨f,g⟩ := real p q
  have h := entry p q
  exact ⟨((h.later 8).2 6529).symm.trans a,((h.later 552).2 6529).symm.trans b,
    ((h.later 1088).2 7609).symm.trans c,((h.later 1088).2 7065).symm.trans d,
    ((h.later 1088).2 6534).symm.trans e,((h.later 5992).2 6529).symm.trans f,
    ((h.later 6256).2 6534).symm.trans g⟩

theorem modified (p q : Bool) :
    let y := edit (run (row true true) 1088) p q
    run y 4904 1=Pair.nand p q ∧ run y 5168 6=(p && q) ∧
    (Pair.detector.fires (run y 5168) ↔ (p && q)=true) := by
  have e : Packed (edit (run (row true true) 1088) p q) (changed p q) :=
    ((((entry true true).later 1088).change 7609 (by decide) p).change 7065 (by decide) q)
  obtain ⟨a,b,c⟩ := altered p q
  exact ⟨((e.later 4904).2 6529).symm.trans a,((e.later 5168).2 6534).symm.trans b,
    (e.later 5168).alarm.trans (by rw [c])⟩

end Rule30.Quad.Command.BobbinStation.Home
