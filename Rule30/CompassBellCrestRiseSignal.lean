import Rule30.CompassBellCrestRiseLive

/-!
The physical output is the mark bit of the actual generation
at every live comparison. Both operands are visible four ticks
or less before this output, with no supplied launch schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Watched (alarm)
open Dial (Stream Equal Live Fault test)

def parse : Word → Word
  | x::y::_::w => if x || y then x :: parse w else []
  | _ => []

theorem parsed (w : Word) : parse (seed w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show seed (b::w)=token b++seed w from List.append_assoc ..]
    cases b <;> simp [token,parse,ih]

def tests (v : Word) := table (parse v)
def code := Dial.code tests
def row (w : Word) := code.row (seed w)

theorem encoded (w : Word) : row w=Dial.board (table w) (seed w) := by
  rw [row,code,Dial.encoded,tests,parsed]

theorem budget (w : Word) :
    code.left.bits.length=155 ∧ code.right.bits.length=2 ∧
      (code.data (seed w)).length=957+6200*(w.length.log2+1)+6*w.length := by
  have g := Dial.budget tests (seed w)
  refine ⟨g.1,g.2.1,?_⟩
  rw [code,g.2.2.2,tests,parsed,sizeTable,length];omega

variable {w : Word} {d : Nat}

theorem timing (w : Word) (t : Nat) :
    Watched.Control.First (row w) t ↔ ∃ d, FirstPass w d ∧ t=400*d+301 := by
  rw [encoded,Dial.timing (filled w)]
  simp only [first]

theorem signal (h : FirstPass w d) : Watched.Control.First (row w) (400*d+301) :=
  (timing _ _).mpr ⟨_,h,rfl⟩

theorem shown (h : Ready w d) (l : d≤w.length.log2) :
    let z := operands w d
    let x := run (row w) (400*d+Dial.delay z)
    x (-1)=z.2 ∧ x 2=z.1 ∧
      run (row w) (400*d+300) 2=(z.1 ^^ z.2) := by
  have g := Dial.operands (before.mpr h) (by rw [sizeTable];omega) (seed w)
  rw [tested] at g
  rw [encoded];exact g

theorem contact (h : Ready w d) (l : d≤w.length.log2) :
    run (row w) (400*d+300) 2=true ↔ target.reports (current w d) := by
  rw [(shown h l).2.2]
  have g := compare h
  rw [Equal,tested] at g
  cases a : (operands w d).1 <;> cases b : (operands w d).2 <;>
    rw [a,b] at g <;> simp_all

theorem verdict (w : Word) : alarm.eventually (row w) ↔ w.count true≠w.count false := by
  rw [encoded,Dial.verdict (filled w)]
  simp only [Equal,tested,operands]
  constructor
  · rintro ⟨i,h⟩ e
    exact h (by rw [e])
  intro h
  apply Classical.byContradiction
  intro e
  exact h (Nat.eq_of_testBit_eq (fun i => Classical.byContradiction (fun b => e ⟨i,b⟩)))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
