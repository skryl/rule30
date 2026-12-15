import Rule30.CompassGrowthCounterRatesSpeed

/-!
One finite table. The live loop label at the end of the halving
program now increments X and enters the indefinitely growing program.
No cell is changed when the two programs are joined.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
open Beacon

abbrev Label := Sum PC Control

def rename {Q : Type} (f : Q → Label) : Two.Instr Q → Two.Instr Label
  | .incX q => .incX (f q)
  | .incY q => .incY (f q)
  | .decX n z => .decX (f n) (f z)
  | .decY n z => .decY (f n) (f z)
  | .halt => .halt

def program : Label → Two.Instr Label
  | .inl (some (.loop,true)) => .incX (.inr (small 1).toControl)
  | .inl q => rename .inl (machine q)
  | .inr q => rename .inr (Beacon.table q)

def early (s : State) : Two.Config Label := ⟨.inl s.pc,s.x,s.y⟩
def late (s : Task) : Two.Config Label := ⟨.inr s.toControl,s.report.x,s.report.y⟩

theorem convert {Q : Type} (f : Q → Label) (p : Q → Two.Instr Q) (c : Two.Config Q)
    (e : program (f c.pc)=rename f (p c.pc)) :
    let d := Two.step p c
    Two.step program ⟨f c.pc,c.x,c.y⟩=⟨f d.pc,d.x,d.y⟩ := by
  simp only [Two.step,e]
  cases p c.pc <;> simp only [rename] <;> try split <;> rfl

theorem early_step (s : State) (h : s.pc≠go .loop true) :
    Two.step program (early s)=early (next s) := by
  apply convert
  cases e : s.pc with
  | none => rfl
  | some pair =>
    rcases pair with ⟨q,b⟩
    cases q <;> cases b <;> first | rfl | exact False.elim (h e)

theorem mapped (s : Task) :
    late s=⟨.inr s.report.pc,s.report.x,s.report.y⟩ := by
  rw [late,Task.report];split <;> rfl

theorem late_step (s : Task) : Two.step program (late s)=late s.onward := by
  rw [mapped,mapped,←s.step]
  exact convert .inr Beacon.table _ rfl

theorem live (s : Task) : ¬Two.stopped program (late s) := by
  have e := s.live
  rw [Two.stopped] at *
  rw [mapped]
  change rename .inr (Beacon.table s.report.pc)≠Two.Instr.halt
  cases f : Beacon.table s.report.pc <;> simp [rename]
  exact e f

theorem bridge : Two.step program (early (final true 0))=late (small 1) := rfl

theorem ends (b : Bool) : Two.stopped program (early (final b 0)) ↔ b=false := by
  cases b
  · exact iff_of_true rfl rfl
  exact iff_of_false (by intro e;cases e) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
