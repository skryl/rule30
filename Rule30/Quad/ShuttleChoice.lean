import Rule30.Quad.ShuttleStage

/-!
Physical selection by a stored bit. "Writable" compares the next record
in two continuations that differ only at the remote data cell in the
row of the NOR. The ordinary orbit never needs a change of cell.
-/
namespace Rule30.Quad.Shuttle
open Radial (nor put)

variable {x : Row} {j : Int} {p q : Stage} {d : Nat}

def replaceData (x : Row) (j : Int) (p : Stage) (d : Nat) (b : Bool) :=
  put x (p.tap j d+2) b

def nextRecord (x : Row) (j : Int) (p q : Stage) (d : Nat) :=
  run x (finish p.read+q.store) (q.slot (j+↑d)+1)

def Writable (x : Row) (j : Int) (p q : Stage) (d : Nat) : Prop :=
  nextRecord (replaceData x j p d true) j p q d ≠
  nextRecord (replaceData x j p d false) j p q d

theorem Listen.record (h : Listen x j p q d) :
    nextRecord x j p q d=nor (x (p.tap j d+1)) (x (p.tap j d+2)) := by
  rw [nextRecord,run_add,h.commit.1.store.2,h.commit.2]

theorem Listen.replace (h : Listen x j p q d) (b : Bool) :
    Listen (replaceData x j p d b) j p q d :=
  edit (i:=p.tap j d+2) (j:=p.tap j d) h (by omega) b

theorem Listen.substitute (h : Listen x j p q d) (b : Bool) :
    nextRecord (replaceData x j p d b) j p q d=nor (x (p.tap j d+1)) b := by
  rw [(h.replace b).record]
  simp [replaceData,put]

theorem Listen.writable (h : Listen x j p q d) :
    Writable x j p q d ↔ x (p.tap j d+1)=false := by
  rw [Writable,h.substitute,h.substitute]
  cases x (p.tap j d+1) <;> decide

theorem Ready.writable (h : Ready x j p q d) :
    Writable (run x (p.access d)) j p q d ↔ x (j+1)=false := by
  rw [h.access.1.writable,h.access.2]

/-- From the NOR, the literal answer reaches home, is archived again
at the other bank, comes back, then enables or disables the other port. -/
structure Outcome (x : Row) (j : Int) (p q : Stage) (d : Nat) (a : Bool) : Prop where
  emitted : step x (p.tap j d+1)=a
  accepted : Ready (run x (finish p.read)) (j+↑d) q p d
  held : run x (finish p.read) (j+↑d+1)=a
  filed : Archive (run x (finish p.read+q.store)) (j+↑d) q p d
  stored : nextRecord x j p q d=a
  restored : run x (finish p.read+q.restore) (j+↑d+1)=a
  visible : run x (finish p.read+q.access d) (q.tap (j+↑d) d+1)=a
  controls : Writable (run x (finish p.read+q.access d)) (j+↑d) q p d ↔ a=false

theorem Listen.outcome (h : Listen x j p q d) :
    Outcome x j p q d (nor (x (p.tap j d+1)) (x (p.tap j d+2))) := by
  obtain ⟨w,e⟩ := h.commit
  refine ⟨(issue h).2,w,e,?_,h.record,?_,?_,?_⟩
  · rw [run_add];exact w.store.1
  · rw [run_add,w.restore.2,e]
  · rw [run_add,w.access.2,e]
  rw [run_add,w.writable,e]

theorem Ready.outcome (h : Ready x j p q d) :
    Outcome (run x (p.access d)) j p q d (nor (x (j+1)) (operand x j p d)) := by
  have a := h.access.1.outcome
  rw [h.access.2] at a
  exact a

theorem Listen.data (h : Listen x j p q d) (b : Bool) :
    Outcome (replaceData x j p d b) j p q d (nor (x (p.tap j d+1)) b) ∧
    ∀ t : Nat, ∀ i>p.tap j d+2+↑t, run (replaceData x j p d b) t i=run x t i := by
  have w := (h.replace b).outcome
  have u := (h.replace b).record.symm.trans (h.substitute b)
  rw [u] at w
  exact ⟨w,Radial.protects _ _ _⟩

/-- Ordinary transfer and both one-cell tests, each with a second
delivery and the corresponding control of a subsequent transfer. -/
def Live (x : Row) (j : Int) (p q : Stage) (d : Nat) : Prop :=
  Listen x j p q d ∧ Writable x j p q d ∧
  Outcome x j p q d (!x (p.tap j d+2)) ∧
  ∀ b : Bool, Outcome (replaceData x j p d b) j p q d (!b)

theorem Listen.live (h : Listen x j p q d) (e : x (p.tap j d+1)=false) :
    Live x j p q d := by
  refine ⟨h,h.writable.mpr e,?_,?_⟩
  · simpa only [e,nor,Bool.false_or] using h.outcome
  intro b
  simpa only [e,nor,Bool.false_or] using (h.data b).1

theorem Ready.live (h : Ready x j p q d) (e : x (j+1)=false) :
    Live (run x (p.access d)) j p q d :=
  h.access.1.live (h.access.2.trans e)

theorem Ready.skip (h : Ready x j p q d) (e : x (j+1)=true) :
    ¬Writable (run x (p.access d)) j p q d ∧
    Live (run x (p.duration d+q.access d)) (j+↑d) q p d := by
  constructor
  · rw [h.writable,e];decide
  rw [run_add]
  apply h.commit.1.live
  rw [h.commit.2,e]
  rfl

def Stage.wait (p : Stage) (d : Nat) := delay p.save+arrival p.read d
def Stage.later (p q : Stage) (d : Nat) := p.wait d+finish p.read+q.access d

theorem Archive.visit (h : Archive x j p q d) :
    Listen (run x (p.wait d)) j p q d ∧
    run x (p.wait d) (p.tap j d+1)=x (p.slot j+1) := by
  rw [Stage.wait,run_add]
  exact ⟨h.restore.1.access.1,h.restore.1.access.2.trans h.restore.2⟩

/-- Select the first writable transfer out of two scheduled ports.
When the first is selected the second may also be writable. -/
def Selection (x : Row) (j : Int) (p q : Stage) (d : Nat) (b : Bool) : Prop :=
  if b then
    ¬Writable (run x (p.wait d)) j p q d ∧
    Live (run x (p.later q d)) (j+↑d) q p d
  else Live (run x (p.wait d)) j p q d

theorem Archive.choose (h : Archive x j p q d) :
    Selection x j p q d (x (p.slot j+1)) := by
  obtain ⟨a,e⟩ := h.visit
  rw [Selection,←e]
  split
  · rename_i f
    refine ⟨fun y => by rw [a.writable.mp y] at f; contradiction,?_⟩
    rw [Stage.later,run_add,run_add]
    apply a.commit.1.live
    rw [a.commit.2,f]
    rfl
  rename_i f
  exact a.live (by exact Bool.eq_false_iff.mpr f)

def replaceRecord (x : Row) (j : Int) (p : Stage) (b : Bool) :=
  put x (p.slot j+1) b

theorem Archive.select (h : Archive x j p q d) (b : Bool) :
    let y := replaceRecord x j p b
    Archive y j p q d ∧
    run y (delay p.save) (j+1)=b ∧
    run y (p.wait d) (p.tap j d+1)=b ∧
    Selection y j p q d b ∧
    ∀ t : Nat, ∀ i>p.slot j+1+↑t, run y t i=run x t i := by
  have a : Archive (replaceRecord x j p b) j p q d :=
    edit (j:=p.slot j) (i:=p.slot j+1) h (by omega) b
  have e : replaceRecord x j p b (p.slot j+1)=b := by simp [replaceRecord,put]
  have u := Archive.choose a
  rw [e] at u
  exact ⟨a,a.restore.2.trans e,a.visit.2.trans e,u,Radial.protects _ _ _⟩

theorem Archive.choice (h : Archive x j p q d) {b : Bool}
    (e : x (p.slot j+1)=b) : Selection x j p q d b := by
  rw [←e]
  exact Archive.choose h

theorem Ready.selected (h : Ready x j p q d) :
    Selection (run x p.store) j p q d (x (j+1)) :=
  Archive.choice h.store.1 h.store.2

theorem Ready.reset (h : Ready x j p q d) :
    ∀ i≤p.slot j, run x p.store i=
      p.archive d (wire q p d) (p.slot j-i).toNat :=
  fun _ hi => cleared h.store.1 hi

theorem Ready.clears (h : Ready x j p q d) {y : Row} (g : Ready y j p q d) :
    ∀ i≤p.slot j, run x p.store i=run y p.store i :=
  fun i hi => (h.reset i hi).trans (g.reset i hi).symm

end Rule30.Quad.Shuttle
