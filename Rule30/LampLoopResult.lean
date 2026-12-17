import Rule30.LampLoopFresh

/-!
A fixed alarm for repeated comparisons on one growing, autonomous
orbit. There is no prearranged list of dates, operands or comparisons.
The separate comparison copies certify the influence of individual
cells. The main orbit evolves under Rule 30 throughout.
-/
namespace Rule30.Quick.LampLoop

open LampNand (transferOf)
open Flag (probe selector matchBit)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A sequence of three instructions starting at ticks one, nine
and seventeen. A low result selects the fourth start at thirty-three.
The first instruction generates the data and register for the next. -/
structure Cycle (u : Row) : Prop where
  first : Short u
  middle : Short (run u 8)
  turn : Turn (run u 8)
  sensitive : Sensitive (run u 8)
  changed : Fresh (run u 8) (run u 16)
  reuse : Reuse (run u 24) false
  alarm : ∀ t≤23, Quick.alarm.fires (run u t) ↔ t=23

variable {x : Nat} {u : Row}

theorem cycle (a : Pace.Active x) (m : mark x=false) (b : Pace.Active (Quick.next x))
    (d : transferOf false (Quick.next (Quick.next x))=true) : Cycle (row x) := by
  have f := turn b d
  have p : mark (Quick.next x)=false := by
    have e := (pair b.1.next d).1
    change enable (Quick.next (Quick.next x))=true at e
    exact Bool.eq_false_iff.mpr fun h => (on_iff b.1).mp e ((LampNand.zero_iff _).mpr h)
  refine ⟨short a m,by rw [a.1.pass];exact short b p,by rw [a.1.pass];exact f,
    by rw [a.1.pass];exact sensitive b d,?_,?_,?_⟩
  · rw [show 16=8+8 by decide,run_add,a.1.pass]
    exact fresh b p d
  · rw [show 24=8+(8+8) by decide,run_add,a.1.pass,run_add,b.1.pass]
    exact (branch b.1.next d).reuse ⟨_,b.1.next,rfl⟩
  intro t l
  rw [a.1.readout]
  constructor
  · rintro ⟨r,v⟩
    have h : t/8=0 ∨ t/8=1 ∨ t=23 := by omega
    rcases h with h|h|h
    · rw [h,word] at v
      exact Bool.noConfusion (m.symm.trans v)
    · rw [h,word,word] at v
      exact Bool.noConfusion (p.symm.trans v)
    exact h
  intro h
  rw [h]
  exact ⟨rfl,(LampNand.zero_iff _).mp d⟩

/-- The first instruction's physical register copies and site four
feed the middle instruction. The selector is set by its other cells. -/
theorem Cycle.selected (c : Cycle u) :
    run u 8 1=true ∧ run u 8 2=true ∧
    run u 9 2=false ∧ run u 9 5=(run u 8 4 ^^ (run u 8 5 || run u 8 6)) ∧
    selector (run u 9)=some (run u 9 5) := by
  have p := c.middle.compare.actual.alarm
  rw [←run_add,←run_add] at p
  have q := p.mp ((c.alarm 23 (by decide)).mpr rfl)
  rw [matchBit,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
  have e := c.middle.flag
  rw [←run_add] at e
  exact ⟨c.first.copies.1,c.first.copies.2,q.1,e,q.2⟩

/-- The actual outcome and all three alternative settings of the two
input cells. Time starts on the middle instruction row. -/
theorem Cycle.truthTable (c : Cycle u) (a b : Bool) :
    let v := probe (run u 9) a b
    Flag.Immediate v ∧ (Issue.command v ↔ b=true) ∧
    Pace.Computes (run v 8) ∧
    (Quick.alarm.fires (run v 14) ↔ a=false ∧ b=run u 9 5) ∧
    (Pace.clocked.fires (run v 16) ↔ ¬(a=false ∧ b=run u 9 5)) := by
  have p : Flag.Compares (run u 9) := by
    rw [show 9=8+1 by decide,run_add]
    exact c.middle.compare
  have w := p a b
  have e : matchBit (selector (run u 9)) a b=true ↔ a=false ∧ b=run u 9 5 := by
    rw [matchBit,c.selected.2.2.2.2,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    simp [eq_comm]
  refine ⟨w.first,w.command,w.second,w.alarm.trans e,?_⟩
  rw [←e]
  have t := w.timing 8 (by decide) (Pace.positive _).1
  rw [show 16=8+8 by decide,t]
  cases matchBit (selector (run u 9)) a b <;> decide

/-- The dates here are consequences of the unedited evolution. -/
theorem Cycle.dates (c : Cycle u) :
    Pace.clocked.fires (run u 1) ∧ Pace.clocked.fires (run u 9) ∧
    Pace.clocked.fires (run u 17) ∧ Quick.alarm.fires (run u 23) ∧
    ¬Pace.clocked.fires (run u 25) ∧ Pace.clocked.fires (run u 33) := by
  obtain ⟨_,_,m,n⟩ := c.turn.toFeedback.decision
  have a := c.middle.fast.2
  rw [←run_add] at a m n
  exact ⟨c.first.computes.1,c.first.fast.2,a,(c.alarm _ (by decide)).mpr rfl,m,n.2⟩

/-- Any 176 consecutive rounds include the start of a full cycle. -/
theorem forever (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧ Cycle (run (row x) (8*j)) := by
  obtain ⟨j,l,r,a,m,b,d⟩ := triple h n
  refine ⟨j,l,r,?_⟩
  rw [h.round]
  exact cycle a m b d

/-- Any 26 consecutive rounds include a real comparison with a
negative outcome. Both instruction intervals are short. -/
theorem miss (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+25 ∧
      let v := run (row x) (8*j)
      Short v ∧ Short (run v 8) ∧ ¬alarm.fires (run v 15) ∧
      Pace.clocked.fires (run v 17) ∧ matchBit (selector (run v 1)) (run v 1 2) (run v 1 5)=false := by
  obtain ⟨j,l,r,a,m,b,p⟩ := two h n
  have e := short a m
  have f : Short (run (row (word x j)) 8) := by rw [a.1.pass];exact short b p
  have g := f.fast
  rw [←run_add,←run_add] at g
  refine ⟨j,l,r,?_⟩
  rw [h.round]
  refine ⟨e,f,g.1,g.2,?_⟩
  have q := e.compare.actual.alarm
  rw [←run_add] at q
  exact Bool.eq_false_iff.mpr fun z => g.1 (q.mpr z)

/-- Standard finite inputs. At each such control change the right
edge has advanced eight places per elapsed round. -/
theorem growing (w : List Bool) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧
      let v := run (code.row (w++[true])) (8*j)
      Cycle v ∧ v (3+↑(w.length+8*j))=true ∧ ∀ i>w.length+8*j, v (3+↑i)=false := by
  obtain ⟨j,l,r,c⟩ := forever (ready (w++[true])) n
  rw [←encoded] at c
  exact ⟨j,l,r,c,high w j⟩

/-- Starting with empty payload already exercises both selector
polarities. The eastern half beyond the two copies starts blank. -/
theorem empty :
    let v := code.row []
    Cycle v ∧ selector (run v 9)=some true ∧
    Cycle (run v 40) ∧ selector (run v 49)=some false := by
  dsimp only
  rw [encoded]
  change Cycle (row 3) ∧ _ ∧ Cycle (run (row 3) 40) ∧ _
  have h : Ready 3 := by decide
  rw [show 40=8*5 by decide,h.round]
  refine ⟨cycle (by decide) (by decide) (by decide) (by decide),?_,
    cycle (by decide) (by decide) (by decide) (by decide),?_⟩
  · change selector (run (row 3) (8*1+1))=some true
    rw [h.phase 1 1 (by decide)]
    decide +kernel
  change selector (run (row 3) (8*6+1))=some false
  rw [h.phase 6 1 (by decide)]
  decide +kernel

end Rule30.Quick.LampLoop
