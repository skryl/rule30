import Rule30.LampStopBorrowSignedInstruction
import Rule30.GridRevisitPhaseForkWakeSubtractRoundWest

/-!
The same composition rule covers the signed operations, three-stage
word tests and scalar instructions. It compiles a whole finite list
to a single body and a single staggered interface.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Triple (route pack)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round (Stock)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

def offset (s : Stock) := 2*(s.lanes.length : Int)
def seam (s : Stock) (j : Int) := j+offset s-↑s.size

structure Program where
  stock : Stock
  eval : Bool → Bool
  through : ∀{x : Row} {j : Int} {c : Bool} {v : List Digit},Port x j c (stock.emit v) →
    Port (run x stock.size) (seam stock j) (eval c) v

def signed (a : Instruction) : Program where
  stock := a.stock
  eval := a.value
  through := by
    intro x j c v h
    rw [seam,Stock.size,a.timing.1,offset,a.timing.2]
    exact a.step h

def mixed (u : List Triple.Chain.Job) : Program where
  stock := Round.plan u
  eval := fun c => Triple.Chain.eval c u
  through := by
    intro x j c v h
    rw [Round.encode] at h
    rw [seam,Stock.size,Round.size,←(Round.timing u).1,offset,←(Round.timing u).2]
    exact Triple.Chain.step h

theorem link (s r : Stock) (v : List Digit) :
    (s.link r).emit v=s.emit (r.emit v) := by
  simp only [Stock.emit,Stock.link,Round.route_append,Round.compose,List.append_assoc]

theorem timing (s r : Stock) :
    (s.link r).size=s.size+r.size ∧ offset (s.link r)=offset s+offset r := by
  simp only [Stock.size,Stock.link,Stock.emit,offset,List.length_append,
    Triple.route_length,Round.process_length]
  constructor <;> omega

theorem place (s r : Stock) (j : Int) : seam (s.link r) j=seam r (seam s j) := by
  rw [seam,seam,seam,(timing s r).1,(timing s r).2]
  omega

def Program.thenDo (a b : Program) : Program where
  stock := a.stock.link b.stock
  eval := fun c => b.eval (a.eval c)
  through := by
    intro x j c v h
    rw [link] at h
    rw [(timing _ _).1,place,run_add]
    exact b.through (a.through h)

def compile : List Program → Program
  | [] => mixed []
  | a::p => a.thenDo (compile p)

theorem compiled (p : List Program) (c : Bool) :
    (compile p).eval c=p.foldl (fun q a => a.eval q) c := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih => exact ih _

theorem head {a b : Program} {x : Row} {j : Int} {c : Bool} {v : List Digit}
    (h : Port x j c ((a.thenDo b).stock.emit v)) :
    Port (run x a.stock.size) (seam a.stock j) (a.eval c) (b.stock.emit v) := by
  apply a.through
  rw [←link];exact h

end Rule30.LampStop.Borrow.Signed
