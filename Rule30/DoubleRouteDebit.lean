import Rule30.DoubleRouteToffoli

/-!
The conditional write has a second use. In the command from offset
+128 to +192 the C counter either holds or decreases. Its raw debit
and the old data are visible together at +143. The new data from
+65 is then either retained or cleared, with an independent physical
intervention test for the stored bit and the debit.
-/
namespace Rule30.Double.Route.Toffoli
open Rotor.Front.Pair.Compass.Switch (Strip)
open Mask

/-- The source state n commands after the first report. -/
def command (w d : Bool) (i j n : Int) :=
  atTime (mask w d) (source (i-min i j) (j-min i j)) n

theorem launch (w d : Bool) (i j : Int) (n : Nat) :
    run (report w d i j) (64*n)=install (mask w d) (command w d i j n) :=
  (stored (mask w d)).launch _ _ _

def debit (w d : Bool) (i j : Int) :=
  decide ((command w d i j 3).c≠(command w d i j 2).c)

theorem debit_eq (w d : Bool) (i j : Int) :
    debit w d i j=(!w) := by
  have p : (command w d i j 2).p=false := by
    rw [command,show (2:Int)=1+1 by decide,atTime_succ,atTime_one]
    simp [State.p,Mask.step,State.next,source,counters,show State.down 13=12 by decide]
    omega
  have a : (command w d i j 2).a=11 := by
    rw [command,show (2:Int)=1+1 by decide,atTime_succ,atTime_one]
    exact (show State.down (State.down 13)=11 by decide)
  have s : command w d i j 3=Mask.step (mask w d) (command w d i j 2) :=
    atTime_succ _ _ 2
  rw [debit,s,Mask.step]
  simp only [p,a,(fields w d).2.2,Bool.false_xor]
  cases w <;> simp <;> omega

/-- Force only the result written at +65. Continue until the raw
debit is available at +143. -/
def storedWrite (x : Row) (v : Bool) :=
  run (put (run x 65) 71 v) 78

/-- Change only the debit wire on that row, leaving 49 ticks to
the following launch. -/
def useDebit (x : Row) (v b : Bool) :=
  run (put (storedWrite x v) 161 (!b)) 49

private def storedWord (x : Nat) (v : Bool) := power 78 (setBit (power 65 x) 6 v)
private def usedWord (x : Nat) (v b : Bool) := power 49 (setBit (storedWord x v) 18 (!b))

private theorem stored_strip {x : Row} {n : Nat} (h : Strip x 0 n) (v : Bool) :
    Strip (storedWrite x v) 143 (storedWord n v) :=
  strip_after (put_strip (strip_after h 65) 6 v) 78

private theorem used_strip {x : Row} {n : Nat} (h : Strip x 0 n) (v b : Bool) :
    Strip (useDebit x v b) 192 (usedWord n v b) :=
  strip_after (put_strip (stored_strip h v) 18 (!b)) 49

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem checked : ∀ (w d : Bool) (t : Fin 4), t≠0 →
    let x := packet w d t
    (power 128 x).testBit 6=(if t=3 then !(w || d) else d) ∧
    ∀ v : Bool, (storedWord x v).testBit 17=(!d) ∧ (storedWord x v).testBit 18=w ∧
      ∀ b : Bool, (usedWord x v b).testBit 6=(v ^^ (d && b)) := by
  decide +kernel

/-- The same register ray already has an exact value at the
intermediate launch. -/
theorem intermediate (w d : Bool) (i j : Int) :
    run (report w d i j) 128 134=(if i=j then !(w || d) else d) := by
  have h := (checked w d (tag i j) (tag_active i j)).1
  have e : tag i j=3 ↔ i=j := by
    unfold tag
    split
    · simp;omega
    split <;> simp <;> omega
  simp only [e] at h
  exact (strip_after (strip w d i j) 128 6).trans h

/-- All four combinations of independently forced data and debit.
The two physical cells at +143 are unaffected by the +65 edit. -/
theorem debit_forced (w d : Bool) (i j : Int) (v b : Bool) :
    let x := report w d i j
    storedWrite x v 160=(!d) ∧ storedWrite x v 161=(!debit w d i j) ∧
    useDebit x v b 198=(v ^^ (d && b)) := by
  rw [debit_eq,Bool.not_not]
  have h := (checked w d (tag i j) (tag_active i j)).2 v
  have a := stored_strip (strip w d i j) v
  exact ⟨(a 17).trans h.1,(a 18).trans h.2.1,
    (used_strip (strip w d i j) v b 6).trans (h.2.2 b)⟩

/-- On the unmodified orbit the stored value is cleared on a
C decrement and retained on a C hold. -/
theorem retain (w d : Bool) (i j : Int) :
    let x := report w d i j
    run x 143 160=(!d) ∧ run x 143 161=(!debit w d i j) ∧
    run x 192 198=(if debit w d i j then false else run x 65 71) := by
  let x := report w d i j
  obtain ⟨a,f,g⟩ := debit_forced w d i j (run x 65 71) (debit w d i j)
  have e : storedWrite x (run x 65 71)=run x 143 := by
    rw [storedWrite,put_same,← run_add]
  change storedWrite x _ 160=_ at a
  change storedWrite x _ 161=_ at f
  change useDebit x _ _ 198=_ at g
  rw [useDebit,← f,put_same,e,← run_add] at g
  refine ⟨e ▸ a,e ▸ f,g.trans ?_⟩
  change (run (report w d i j) 65 71 ^^ (d && debit w d i j))=_
  rw [(outputs w d i j).new,debit_eq]
  cases w <;> cases d <;> cases decide (i=j) <;> decide

/-- Explicit output at the third following launch. -/
theorem result (w d : Bool) (i j : Nat) :
    run (row w d i j) (2048*min i j+192) 198=(w && (d ^^ decide (i=j))) := by
  rw [run_add,arrives,(retain w d i j).2.2,(outputs w d i j).new,debit_eq,
    decide_eq_decide.mpr (show ((i:Int)=j) ↔ i=j by omega)]
  cases w <;> cases d <;> cases decide (i=j) <;> decide

end Rule30.Double.Route.Toffoli
