import Rule30.TwoQuotientCompile
import Rule30.TwoRayReturn

/-!
Physical interface for the finite compiler. Every intermediate
instruction, including failed attempted divisions, runs on the short
stored-program layout. The checkpoint clock is still external.
-/
namespace Rule30.Two.Quotient
open Ray.Stored (input)
open Ray.Field (Board Ready board)
open Ruler
variable {Q : Type} [DecidableEq Q] (alphabet : Alphabet Q) (p : Program Q)

def encode (s : State Q) := input (table alphabet p) (initial alphabet p s)

def visit (s : State Q) (n : Nat) :=
  iterateSource Board.advance (board (encode alphabet p s)) (clock p s n)

theorem physical (s : State Q) (n : Nat) :
    Ready (visit alphabet p s n) (table alphabet p)
      (initial alphabet p (iterateSource (next p) s n)) := by
  rw [← compiled]
  exact Ray.Field.trajectory _ _ _

theorem measured (s : State Q) (n : Nat) :
    let z := visit alphabet p s n
    let k := (layout alphabet p).length
    z.lane k true=Ray.unary (iterateSource (next p) s n).2 ∧
    z.lane k false=Ray.unary 0 ∧
    (z.read 6=true ↔ done p (iterateSource (next p) s n)) := by
  have a := physical alphabet p s n
  have b := boundary alphabet p s n
  rw [compiled] at b
  exact ⟨a.lane true,a.lane false,a.halt.trans b.2.2⟩

theorem observed (s : State Q) :
    let z := board (encode alphabet p s)
    Halts (next p) (done p) s ↔ ∃ k, frame z.row (z.clock k) (z.tap 6)=true :=
  (correct alphabet p s).trans (Ray.Field.correct _ _)

end Rule30.Two.Quotient
