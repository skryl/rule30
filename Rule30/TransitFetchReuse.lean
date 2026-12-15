import Rule30.TransitFetchJob

/-!
A single finite autonomous row executes every requested visit and
returns all test and instruction storage for the next use. The
common clock can have arbitrary length. Program and data are free
on the same timetable.
-/
namespace Rule30.Transit.Fetch.Job
open Ruler (frame)
open Spool (Table period total)

variable {n w i : Nat} (r : Job) (s : Table r.length n)

def seed (w : Nat) (a b : Bool) :=
  s.seed w a b (code r.bits r.length)

def date (u i : Nat) := period s.width r.length*u+s.tick i

def selector (a b : Bool) (w i : Nat) := b ^^ (a && total w i)

theorem installed (w : Nat) (a b : Bool) :
    s.Ready w 0 (r.seed s w a b) := s.installed w a b _

theorem patch (w : Nat) (a b : Bool) (j : Int) (h : j< -2-↑r.length ∨ ↑s.width≤j) :
    r.seed s w a b j=false := s.exterior _ _ _ _ _ h

theorem literal (w : Nat) (a b : Bool) :
    r.seed s w a b (-1)=a ∧ r.seed s w a b (-2)=b := ⟨rfl,rfl⟩

theorem independent (w : Nat) (a b c d : Bool) (j : Int)
    (h : j≠ -1) (g : j≠ -2) :
    r.seed s w a b j=r.seed s w c d j := by simp [seed,Table.seed,h,g]

theorem boundary (u : Nat) (a b : Bool) (e : w<2^n) (l : i≤n) :
    let y := frame (r.seed s w a b) (r.date s u i)
    (s.marker w i).fires y ∧ y (-1)=a ∧ y (-2)=selector a b w i ∧
      Holds y r.bits r.length := by
  have h := r.installed s w a b
  have g : Spool.Blank (r.seed s w a b) s.width := by
    simpa only [Ruler.origin] using s.input h 0
  have z := s.output l e a b (code r.bits r.length)
  refine ⟨s.recurring h l u,?_,?_,?_⟩
  · exact (g.repeat _ _ _ _ (by omega)).trans z.1
  · exact (g.repeat _ _ _ _ (by omega)).trans z.2.1
  intro j v
  exact (g.repeat _ _ _ _ (by unfold cell;omega)).trans (z.2.2 j v)

theorem early (u : Nat) (l : i<n) {j : Nat} (g : j<r.size) :
    r.date s u i+r.tick j+2<r.date s u (i+1) := by
  have b := s.enough l
  have c := r.within g
  have d := (s.time_step l).1
  unfold date
  omega

theorem recurring (u : Nat) (a b : Bool) (e : w<2^n) (l : i<n) :
    let x := r.seed s w a b
    let y := frame x (r.date s u i)
    let z := frame x (r.date s u (i+1))
    (s.marker w i).fires y ∧ y (-2)=selector a b w i ∧
    r.Runs y ∧ (s.marker w (i+1)).fires z ∧
    z (-2)=(y (-2) ^^ (a && w.testBit i)) ∧ Holds z r.bits r.length := by
  have h := r.boundary s u a b e (Nat.le_of_lt l)
  have g := r.boundary s u a b e l
  refine ⟨h.1,h.2.2.1,r.run h.2.2.2.ready (Nat.le_refl _),g.1,?_,g.2.2.2⟩
  rw [h.2.2.1,g.2.2.1,selector,selector,total]
  cases a <;> simp [Bool.xor_assoc]

end Rule30.Transit.Fetch.Job
