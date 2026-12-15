import Rule30.DoubleRouteSeed

/-!
At the next command, sites 71 and 72 are the old data and the
result of conditionally complementing it on unequal counters. Both
inputs to the write can be forced independently on the actual run.
-/
namespace Rule30.Double.Route
open Rotor.Front.Pair.Compass.Switch (Strip)

/-- Set one physical cell and leave every other site alone. -/
def put (x : Row) (j : Int) (u : Bool) : Row := fun k => if k=j then u else x k

theorem put_same (x : Row) (j : Int) : put x j (x j)=x := by
  funext k
  by_cases h : k=j <;> simp [put,h]

def setBit (x i : Nat) (b : Bool) :=
  if x.testBit i=b then x else x ^^^ 2^i

theorem put_strip {x : Row} {p : Int} {v : Nat} (h : Strip x p v) (k : Nat) (b : Bool) :
    Strip (put x (p+k) b) p (setBit v k b) := by
  intro i
  rw [put,setBit]
  by_cases e : i=k
  · subst i
    rw [if_pos rfl]
    split
    · exact Eq.symm (by assumption)
    rename_i a
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl]
    revert a
    cases v.testBit k <;> cases b <;> decide
  rw [if_neg (by omega),h]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (Ne.symm e),Bool.xor_false]

/-- Override only the comparison gate at +1. -/
def sent (x : Row) (r : Bool) := run (put (run x 1) 9 r) 7

/-- Force the data cell at +8 after the independent gate intervention.
The result is the full row at the next command. -/
def force (x : Row) (r d : Bool) := run (put (sent x r) 19 d) 56

private def sentWord (v : Nat) (r : Bool) := power 7 (setBit (power 1 v) 8 r)
private def forceWord (v : Nat) (r d : Bool) := power 56 (setBit (sentWord v r) 11 d)

theorem sent_strip {x : Row} {v : Nat} (h : Strip x 0 v) (r : Bool) :
    Strip (sent x r) 8 (sentWord v r) :=
  strip_after (put_strip (strip_after h 1) 8 r) 7

theorem force_strip {x : Row} {v : Nat} (h : Strip x 0 v) (r d : Bool) :
    Strip (force x r d) 64 (forceWord v r d) :=
  strip_after (put_strip (sent_strip h r) 11 d) 56

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem checked : ∀ (w : Bool) (t : Fin 4), t≠0 →
    let v := packet w t
    let next := power 64 v
    (power 1 v).testBit 8=decide (t≠3) ∧
    next.testBit 7=w ∧ next.testBit 8=(w ^^ decide (t≠3)) ∧
    next.testBit 9=decide (t≠2) ∧ next.testBit 10=decide (t≠1) ∧
    ∀ r : Bool, (sentWord v r).testBit 11=w ∧
      ∀ d : Bool, (forceWord v r d).testBit 8=(d ^^ r) := by
  decide +kernel

/-- The gate has no effect on the data input. Both cells have
independent influence on the new bit, for every choice of their
values and on all three possible branches. -/
theorem forced (w : Bool) (i j : Int) (r d : Bool) :
    sent (arrival w i j) r 19=w ∧ force (arrival w i j) r d 72=(d ^^ r) := by
  have e := (checked w (tag i j) (tag_active i j)).2.2.2.2.2 r
  exact ⟨(sent_strip (strip w i j) r 11).trans e.1,
    (force_strip (strip w i j) r d 8).trans (e.2 d)⟩

/-- A four-cell physical register at the next command. The last two
cells are positive copies of the two zero tests. -/
structure Register (x : Row) (w : Bool) (i j : Int) : Prop where
  old : x 71=w
  new : x 72=(w ^^ decide (i≠j))
  b : x 73=decide (i≤j)
  c : x 74=decide (j≤i)

/-- An untouched Rule 30 trajectory from the first enabled report. -/
theorem write (w : Bool) (i j : Int) :
    let x := arrival w i j
    run x 1 9=decide (i≠j) ∧ run x 8 19=w ∧ Register (run x 64) w i j := by
  have p := strip w i j
  have h := strip_after p 64
  obtain ⟨a,b,c,d,e,_⟩ := checked w (tag i j) (tag_active i j)
  have g : (tag i j≠3 ↔ i≠j) ∧ (tag i j≠2 ↔ i≤j) ∧ (tag i j≠1 ↔ j≤i) := by
    unfold tag
    split
    · simp;omega
    split <;> simp <;> omega
  rw [decide_eq_decide.mpr g.1] at a c
  rw [decide_eq_decide.mpr g.2.1] at d
  rw [decide_eq_decide.mpr g.2.2] at e
  have f := (forced w i j (run (arrival w i j) 1 9) false).1
  rw [sent,put_same,← run_add] at f
  exact ⟨(strip_after p 1 8).trans a,f,(h 7).trans b,(h 8).trans c,
    (h 9).trans d,(h 10).trans e⟩

theorem compare (w : Bool) (i j : Nat) :
    let x := install (table w) (State.pulse i j)
    let t := 2048*min i j
    run x (t+1) 9=decide (i≠j) ∧ run x (t+8) 19=w ∧ Register (run x (t+64)) w i j := by
  dsimp only
  rw [run_add,run_add,run_add,arrives,← decide_eq_decide.mpr
    (show ((i:Int)≠j) ↔ i≠j by omega)]
  exact write w i j

end Rule30.Double.Route
