import Rule30.DiagonalBinary
import Rule30.DiagonalDelay

/-!
The original three-state diagonal transducer itself is an exact instance
of the block assumptions. A single digit suffices to reset its command.
-/
namespace Rule30.Diagonal.Sections

def cell : Blocks Key Digit where
  width := 1
  passes := 1
  code d _ := d
  keys q := [q]
  prior q d := takeBack d (digit q)
  emit _ d := classify d
  positive := by decide
  separate _ _ h := h 0 (by decide)
  length _ := rfl

theorem cell_works : cell.Works := by
  intro q d u
  have first (v : Tape) : enc q (cell.put (cell.prior q d) v) 0=d := by
    change send (takeBack d (digit q)) (digit q)=d
    simp [send,takeBack,localRule,Bool.xor_assoc]
  have rest (v : Tape) (a : Digit) (n : Nat) :
      cell.put a v (n+1) = v n := by simp [Blocks.put,cell]
  have step (a : Digit) : send a (digit (classify d)) = send a d := by
    rcases d with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  change enc q (cell.put (cell.prior q d) u)=cell.put d (enc (classify d) u)
  funext i
  induction i with
  | zero => exact first u
  | succ i ih =>
    rw [enc,rest,rest]
    cases i with
    | zero => rw [first,enc,step]
    | succ i => rw [ih,rest,enc]

theorem cell_distinct : cell.Distinct := by
  intro q r h
  have eq := h mark
  cases q <;> cases r <;> first | rfl | contradiction

theorem cell_unit (u : Tape) (d : Nat) :
    drop (turn u) (d+1) =
    applyKeys (cell.keys (classify (turn u d))) (drop u (d+1)) := cut u d

end Rule30.Diagonal.Sections
