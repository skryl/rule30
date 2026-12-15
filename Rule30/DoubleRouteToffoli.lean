import Rule30.DoubleRouteWrite

/-!
A physical Toffoli gate controlled by the equality of two signed
counter dates. Two independent data bits live in the mask. At the
next command they meet the comparison result in three adjacent cells.
All four outputs below are literal cells one tick into that command.
-/
namespace Rule30.Double.Route.Toffoli
open Rotor.Front.Pair.Compass.Switch (Strip)

def mask (w d : Bool) : Mask.Table :=
  let m : Nat := if w then (if d then 45525 else 14226) else (if d then 15632 else 43643)
  fun i => m.testBit i.val

theorem fields (w d : Bool) :
    mask w d 7=w ∧ mask w d 9=(!d) ∧ mask w d 11=(!w) := by
  cases w <;> cases d <;> decide

theorem ready (w d : Bool) : Ready (mask w d) 13 := by
  unfold Ready
  cases w <;> cases d <;> decide

def source (i j : Int) := counters 13 i j

def row (w d : Bool) (i j : Int) := install (mask w d) (source i j)

def report (w d : Bool) := here (mask w d) 13

theorem arrives (w d : Bool) (i j : Nat) :
    run (row w d i j) (2048*min i j)=report w d i j :=
  reach (mask w d) 13 i j

theorem panel_eq (w d : Bool) : panel (mask w d) 13=134540628 := by
  cases w <;> cases d <;> decide +kernel

/-- All data and counter choices give the same upper half-line. -/
theorem controller (w d : Bool) (i j : Int) : Strip (report w d i j) 208 134540628 := by
  have h := (ready w d).controller i j
  rw [panel_eq] at h
  exact h

set_option maxRecDepth 5000 in
private theorem backward : power 1840 134540628=136170513 := by decide +kernel

def packet (w d : Bool) (t : Fin 4) :=
  Pulse.loaded (mask w d) 136170513 0 (fun _ => t)

theorem strip (w d : Bool) (i j : Int) :
    Strip (report w d i j) 0 (packet w d (tag i j)) := by
  have h := (ready w d).strip i j
  rw [panel_eq,backward] at h
  exact h

/-- All three inputs are active low. -/
structure Inputs (x : Row) (q w d : Bool) : Prop where
  data : x 70=(!d)
  enable : x 71=(!w)
  equal : x 72=(!q)

/-- Read four individual cells at one instant. The old data remains
available separately from the new data. -/
structure Outputs (x : Row) (q w d : Bool) : Prop where
  new : x 71=(d ^^ (w && q))
  equal : x 73=q
  enable : x 80=w
  old : x 82=d

/-- The physical update at the receiving cell uses all eight input triples. -/
theorem update {x : Row} {q w d : Bool} (h : Inputs x q w d) :
    Rule30.step x 71=(d ^^ (w && q)) := by
  change (x 70 ^^ (x 71 || x 72))=_
  rw [h.data,h.enable,h.equal]
  cases d <;> cases w <;> cases q <;> decide

/-- Overwrite just the earlier active-low comparison result. -/
def select (x : Row) (q : Bool) := run (put (run x 1) 9 (!q)) 63

private def selected (v : Nat) (q : Bool) :=
  power 63 (setBit (power 1 v) 8 (!q))

private theorem select_strip {x : Row} {v : Nat} (h : Strip x 0 v) (q : Bool) :
    Strip (select x q) 64 (selected v q) :=
  strip_after (put_strip (strip_after h 1) 8 (!q)) 63

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem checked : ∀ (w d : Bool) (t : Fin 4), t≠0 →
    let v := packet w d t
    let y := power 64 v
    (power 1 v).testBit 8=(!decide (t=3)) ∧
    y.testBit 6=(!d) ∧ y.testBit 7=(!w) ∧ y.testBit 8=(!decide (t=3)) ∧
    (y.testBit 9 || y.testBit 10)=true ∧
    ∀ q : Bool,
      let z := power 1 (selected v q)
      z.testBit 6=(d ^^ (w && q)) ∧ z.testBit 8=q ∧
      z.testBit 15=w ∧ z.testBit 17=d := by
  decide +kernel

/-- At the first report, equality travels from the joint gate to
a register next to the other two inputs at the following command. -/
theorem transport (w d : Bool) (i j : Int) :
    let x := report w d i j
    let y := run x 64
    run x 1 9=(!decide (i=j)) ∧ Inputs y (decide (i=j)) w d ∧
      (y 73 || y 74)=true := by
  have a := strip w d i j
  have h := strip_after a 64
  obtain ⟨g,b,c,e,f,_⟩ := checked w d (tag i j) (tag_active i j)
  have t : tag i j=3 ↔ i=j := by
    unfold tag
    split
    · simp;omega
    split <;> simp <;> omega
  rw [decide_eq_decide.mpr t] at g e
  refine ⟨(strip_after a 1 8).trans g,⟨(h 6).trans b,(h 7).trans c,(h 8).trans e⟩,?_⟩
  rw [← h 9,← h 10] at f
  exact f

/-- Forcing the earlier result chooses the branch for every report
and every pair of data bits. No other cell is edited. -/
theorem forced (w d : Bool) (i j : Int) (q : Bool) :
    Outputs (Rule30.step (select (report w d i j) q)) q w d := by
  have h := strip_after (select_strip (strip w d i j) q) 1
  rw [run,run] at h
  obtain ⟨a,b,c,e⟩ := (checked w d (tag i j) (tag_active i j)).2.2.2.2.2 q
  exact ⟨(h 6).trans a,(h 8).trans b,(h 15).trans c,(h 17).trans e⟩

theorem outputs (w d : Bool) (i j : Int) :
    Outputs (run (report w d i j) 65) (decide (i=j)) w d := by
  have h := forced w d i j (decide (i=j))
  rw [select,← (transport w d i j).1,put_same,← run_add] at h
  exact h

/-- A second independent intervention just at the receiving register
also selects the result. This proves the branch can act locally at
the next instruction. -/
theorem received (w d : Bool) (i j : Int) (q : Bool) :
    Outputs (Rule30.step (put (run (report w d i j) 64) 72 (!q))) q w d := by
  let x := run (report w d i j) 64
  obtain ⟨_,h,f⟩ := transport w d i j
  have old : Outputs (Rule30.step x) (decide (i=j)) w d := outputs w d i j
  have a : Inputs (put x 72 (!q)) q w d := ⟨h.data,h.enable,rfl⟩
  have e₁ (y : Row) : Rule30.step (put y 72 (!q)) 80=Rule30.step y 80 := rfl
  have e₂ (y : Row) : Rule30.step (put y 72 (!q)) 82=Rule30.step y 82 := rfl
  refine ⟨update a,?_,(e₁ x).trans old.enable,(e₂ x).trans old.old⟩
  change ((!q) ^^ (x 73 || x 74))=_
  change (x 73 || x 74)=true at f
  rw [f]
  cases q <;> decide

/-- The full autonomous computation on two unbounded inputs. -/
theorem compare (w d : Bool) (i j : Nat) :
    let x := row w d i j
    let t := 2048*min i j
    run x (t+1) 9=(!decide (i=j)) ∧
    Inputs (run x (t+64)) (decide (i=j)) w d ∧
    Outputs (run x (t+65)) (decide (i=j)) w d := by
  dsimp only
  rw [run_add,run_add,run_add,arrives,← decide_eq_decide.mpr
    (show ((i:Int)=j) ↔ i=j by omega)]
  exact ⟨(transport w d i j).1,(transport w d i j).2.1,outputs w d i j⟩

end Rule30.Double.Route.Toffoli
