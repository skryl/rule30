import Rule30.TwoRayRespond

/-!
Single-answer causality at every occurrence of any two-way branch.
The test controls the program counter. Forcing its result does not
change the arithmetic already performed by that instruction.
-/
namespace Rule30.Two.Ray.Field
open Ruler
open Stored (input)
variable {m : Nat} {s : Board} {p : Table m} {c : State m}

def splitTest (op : Instr (Label m)) : Prop :=
  match op with
  | .decX a b | .decY a b => a≠b
  | _ => False

theorem changes (p : Table m) (c : State m) (v : Bool) :
    (choose p c (!v)).pc≠(choose p c v).pc ↔ splitTest (p c.pc) := by
  simp only [choose]
  cases p c.pc <;> cases v <;> simp [branch,splitTest,ne_comm]

def alternate (p : Table m) (c : State m) :=
  choose p c (!(decide (count c (selects (p c.pc))=0)))

theorem Ready.signal (h : Ready s p c) :
    answer s.row=decide (count c (selects (p c.pc))=0) := by
  rw [h.gate.output]
  have e (n : Nat) : (!unary n 0)=decide (n=0) := by cases n <;> simp [unary]
  cases selects (p c.pc)
  · exact e c.y
  exact e c.x

theorem Ready.changes (h : Ready s p c) :
    ((alternate p c).pc≠(step p c).pc ↔ splitTest (p c.pc)) ∧
    (alternate p c).x=(step p c).x ∧ (alternate p c).y=(step p c).y := by
  refine ⟨?_,rfl,rfl⟩
  have e := Field.changes p c (answer s.row)
  rwa [h.normal,h.signal] at e

def Board.edited (s : Board) := s.reply (!answer s.row)

theorem Ready.edited (h : Ready s p c) : Ready s.edited.respond p (alternate p c) := by
  rw [alternate,← h.signal]
  exact h.respond _

/-- Intervene once, after instruction number n. All subsequent rows
are produced autonomously from that one modified post-test row. -/
theorem switch (p : Table m) (c : State m) (n : Nat) :
    let s := iterateSource Board.advance (board (input p c)) n
    let u := iterateSource (step p) c n
    let z := s.edited
    (∀ j, z.row j≠frame s.row 14 j ↔ j=5) ∧ z.prior=s ∧
    ((alternate p u).pc≠(step p u).pc ↔ splitTest (p u.pc)) ∧
    (alternate p u).x=(step p u).x ∧ (alternate p u).y=(step p u).y ∧
    (∀ k, Ready (iterateSource Board.advance z.respond k) p
      (iterateSource (step p) (alternate p u) k)) ∧
    (Halts (step p) (stopped p) (alternate p u) ↔
      ∃ k, frame z.row (z.pause+z.respond.clock k) (z.tap 6)=true) := by
  intro s u z
  have h : Ready s p u := trajectory p c n
  refine ⟨s.one,h.prior _,h.changes.1,h.changes.2.1,h.changes.2.2,h.edited.trajectory,?_⟩
  rw [alternate,← h.signal]
  exact h.accepts _

/-- A list of optional overrides describes successive diagnostic copies.
The usual all-none path has exactly the unedited step times and rows. -/
def Board.path (s : Board) : List (Option Bool) → Board
  | [] => s
  | a::r => ((s.reply (a.getD (answer s.row))).respond).path r

def path (p : Table m) (c : State m) : List (Option Bool) → State m
  | [] => c
  | a::r => path p (choose p c (a.getD (decide (count c (selects (p c.pc))=0)))) r

theorem Ready.path (h : Ready s p c) (v : List (Option Bool)) :
    Ready (s.path v) p (Field.path p c v) := by
  induction v generalizing s c with
  | nil => exact h
  | cons a r ih =>
    rw [Board.path,Field.path,h.signal]
    exact ih (h.respond _)

theorem Ready.ordinary (h : Ready s p c) (n : Nat) :
    s.path (List.replicate n none)=iterateSource Board.advance s n := by
  induction n generalizing s c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Board.path,Option.getD_none,s.normal,h.same,iterateSource]
    exact ih h.advance

end Rule30.Two.Ray.Field
