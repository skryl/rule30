import Rule30.RecurrentPair

/-!
Follow a gate output over 1293 further ticks. In a diagnostic copy
the gate output alone is complemented. At receipt a shared readout
row contains both the transmitted bit and the old register value.
-/
namespace Rule30.Recurrent.Far
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def emit (x : Row) (e : Bool) : Row := if e then probe false x else run x 4

def receipt (x : Row) (e : Bool) : Row := run (emit x e) 1293

private def initialWord (g h e : Bool) :=
  let w := evolve (join 1 1330 (prior 70) (packet (pair g h))) 4
  if e then w ^^^ (1 <<< 1398) else w

def received (g h e : Bool) : Nat :=
  [0x451d341ba2,0x3009f7b941,0x47d1e6c53,0xbb59c4e448,0x3f166feade,0xd529b6d644,0x5fc54ac614,0x425db6d644][index g h e]!

private def plan (g h e : Bool) := parse
  ["3333333333333333333333333333333333333333313333333333333333333333133333313333333331331333333331333333333333333333333333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333333313313333333333333333133333313333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333331133",
   "33333333333333333333333333333333333333333133333333333333333333331333333133333333313313333333313333333333333333333333333133333333333333133333333133333333333333333333331331333333333333333333333333333333333333311333333333333133331333333333333333333333333333333313333333333333133333333331333333333333333113313333333333131333333333333113333333333133333333333333331333333333333333313333333333333313333133333333333331333333131333333333313333333333333333331133333",
   "333333133333333333333333331133333333333333333333333333333133333333333333333333333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333333313313333333333333333133333313333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133131",
   "333333133333333333333333331133333333333333333333333333333133333333333333333333333331333333333333331333333331333333333333333133133333333333333331333333333333333333333333333333333333333333333131333333333333313333333333333133333333333333333313333333333331333333333333333333333333333333333333333333333333333333333333331331333333333333333331333113333333333333333333333333331331333333331333331333333133333333333333333333333333331333333333331333333133133133311",
   "333333333331133333333333333333333333333313333333133333313333333331331333333331333333333333333333333333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333333313313333333333333333133333313333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333333313313333333333333331",
   "3333333333311333333333333333333333333333133333331333333133333333313313333333313333333333333333333333333133333333333333133333333133333333333333313313333333131333333333333333113333133333333333333333333313333333333333333333333133333333333331133333333331133333333333333133333333333333133333333333133333333333333333333333333133133333333333333333333333333333333333313333333333313333313333313133333333333333333313133333333333333333333333333333333333333333331331133",
   "333333331133333333333333333333333333333133333333333333333333333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133333333133333333333333313313333333333333333133333313333331333333333333331333333331333333333333333133133333333333333331333333133333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333333133331313",
   "3333333311333333333333333333333333333331333333333333333333333333313333333333333313333333313333333333333331331333333333333333313333331333333133333333333113333333313333333133333331333331333333333333333333133333333313333333333333133131333333333333333333333333333333133333333333333313331333333333333333333333113333313333333333131333333333331333333333333333333333333333331333333333333311333333333333333333333333333331333333333333333333333333113333333333333333311"][index g h e]!

set_option maxRecDepth 9000 in
private theorem issue_0 :
    elapsed (plan false false false) = 1293 ∧
    checkSteps (received false false false) 40 2021 (initialWord false false false) (plan false false false) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_1 :
    elapsed (plan false false true) = 1293 ∧
    checkSteps (received false false true) 40 2021 (initialWord false false true) (plan false false true) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_2 :
    elapsed (plan false true false) = 1293 ∧
    checkSteps (received false true false) 40 2021 (initialWord false true false) (plan false true false) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_3 :
    elapsed (plan false true true) = 1293 ∧
    checkSteps (received false true true) 40 2021 (initialWord false true true) (plan false true true) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_4 :
    elapsed (plan true false false) = 1293 ∧
    checkSteps (received true false false) 40 2021 (initialWord true false false) (plan true false false) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_5 :
    elapsed (plan true false true) = 1293 ∧
    checkSteps (received true false true) 40 2021 (initialWord true false true) (plan true false true) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_6 :
    elapsed (plan true true false) = 1293 ∧
    checkSteps (received true true false) 40 2021 (initialWord true true false) (plan true true false) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem issue_7 :
    elapsed (plan true true true) = 1293 ∧
    checkSteps (received true true true) 40 2021 (initialWord true true true) (plan true true true) = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private theorem checked (g h e : Bool) :
    elapsed (plan g h e) = 1293 ∧
    checkSteps (received g h e) 40 2021 (initialWord g h e) (plan g h e) = true := by
  cases g <;> cases h <;> cases e
  · exact issue_0
  · exact issue_1
  · exact issue_2
  · exact issue_3
  · exact issue_4
  · exact issue_5
  · exact issue_6
  · exact issue_7


variable {x : Row} {g h : Bool}

theorem Running.emitted (r : Running x (pair g h)) (e : Bool) :
    emit x e 72 = (g ^^ e) := by
  have a := r.issue.2.1
  cases e
  · change gate x 0 = (g ^^ false)
    simp [a]
  · rw [emit,if_pos rfl,edit_output,a]
    simp

theorem Running.received (r : Running x (pair g h)) (e : Bool) :
    Has (receipt x e) (-33) 40 (Far.received g h e) := by
  have a := (before r.base 70 (by decide)).append r.data
  have q := a.after (m:=2021) 4 (by decide)
  have b : Has (emit x e) (-1326) 2021 (initialWord g h e) := by
    cases e
    · exact q
    · exact changed q 1398
  have d := sound b (checked g h e).2
  rw [(checked g h e).1] at d
  exact d

def write (y : Row) (f : Bool) : Row :=
  if f then toggle (run y 11) (-10) else run y 11

private def checkWrite (g h e f : Bool) :=
  let w := received g h e
  let a := evolve w 11
  let b := if f then a ^^^ (1 <<< 12) else a
  w.testBit 22 = (g ^^ e) ∧ w.testBit 30 = h ∧ a.testBit 12 = !h ∧
    (evolve b 2).testBit 11 = ((h ^^ f) ^^ (g ^^ e))

private theorem localWrite (g h e f : Bool) : checkWrite g h e f := by
  unfold checkWrite
  decide +revert +kernel

/-- The two edits are independent. The first tests the computed
signal and the second tests a complemented copy of the stored bit
two ticks before the receiving write. -/
theorem Running.controlled (r : Running x (pair g h)) (e f : Bool) :
    receipt x e (-11) = (g ^^ e) ∧
    receipt x e (-3) = h ∧
    run (receipt x e) 11 (-10) = !h ∧
    run (write (receipt x e) f) 2 (-9) = ((h ^^ f) ^^ (g ^^ e)) := by
  have v := r.received e
  have a := v.after (m:=18) 11 (by decide)
  have b : Has (write (receipt x e) f) (-22) 18
      (if f then evolve (Far.received g h e) 11 ^^^ (1 <<< 12)
       else evolve (Far.received g h e) 11) := by
    cases f
    · exact a
    · exact changed a 12
  have z := localWrite g h e f
  unfold checkWrite at z
  dsimp only at z
  rw [v 22 (by decide),v 30 (by decide),a 12 (by decide),
    b.after (m:=14) 2 (by decide) 11 (by decide)] at z
  exact z

theorem Running.delayed (r : Running x (pair g h)) :
    run x 1297 (-11) = gate x 0 ∧
    run x 1297 (-3) = h ∧
    run x 1308 (-10) = !h ∧
    run x 1310 (-9) = (h ^^ gate x 0) := by
  have z := r.controlled false false
  simp only [receipt,emit,if_neg (by decide : ¬false=true),write,← run_add,Bool.xor_false] at z
  rw [r.issue.2.1]
  exact z

/-- The receiving bit becomes the old value on the next visit.
The next command comes from the same moving feedback gate. -/
theorem Running.link (r : Running x (pair g h)) :
    run (frame x 4) 1297 (-3) = run x 1310 (-9) ∧
    gate (frame x 4) 0 = !(gate x 0) ∧
    run (frame x 4) 1310 (-9) = (run x 1310 (-9) ^^ gate (frame x 4) 0) := by
  rw [r.advance.delayed.2.1,r.delayed.2.2.2,r.advance.delayed.2.2.2,
      r.issue.2.1,r.advance.issue.2.1]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Recurrent.Far
