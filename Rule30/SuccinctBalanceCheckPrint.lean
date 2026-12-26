import Rule30.SuccinctBalanceCheckWrite
import Rule30.SuccinctBalanceEast

/-! Random access to every raw initial site from a compact word, with at most one operand lookup. The eastern header and the western register bank use no population computation. -/
namespace Rule30.Succinct.Charge.Check
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
variable {y : Row} {p q a b e u : Bool} {m f : Nat} {w : List Bool}

open LampStop.Carrier29 (word tip cells)
def padded (v : Word) : Word :=
  .join (.join (.lit (List.replicate 6 true)) v) (.zeros (width v.width-v.width))
def fields (v : Word) : Word :=
  .join (padded v) (.zeros (202*(padded v).width))

theorem literal (v : Word) : (padded v).expand=pad v.expand := by
  simp only [padded,Word.expand,Word.zeros_expand,pad,Word.length]

theorem expanded (v : Word) : (fields v).expand=form (pad v.expand) := by
  rw [fields,Word.expand,Word.zeros_expand,form,←Word.length,literal]

def span (v : Word) := 715*(fields v).width
def operandCell (v : Word) (j : Nat) :=
  (LampStop.Carrier29.word ((fields v).bit (j/715)) (23+5*(j/715))).testBit (j%715)

theorem literalAt (v : Word) (j : Nat) (l : j<span v) :
    cells (form (pad v.expand)) 23 j=operandCell v j := by
  unfold span at l
  rw [←expanded,Charge.one _ _ _ (by rw [Word.length];omega),operandCell,
    Word.in_range _ _ (by omega)]

def east (v : Word) (j : Nat) :=
  if j<span v then operandCell v (span v-1-j) else tip true (j-span v)

def printAt (v : Word) (p q a b e : Bool) : Row := fun i =>
  if i≤ -2 then coupled [] (Selector.board p q a b e) true i else east v (i+1).toNat

theorem exactRow (v : Word) (p q a b e : Bool) :
    printAt v p q a b e=board v.expand p q a b e := by
  funext i
  rw [printAt,board,coupled,coupled,seed,seed]
  split
  next l => rfl
  next l =>
    have f : 715*(form (pad v.expand)).length=span v := by rw [←expanded,Word.length,span]
    rw [if_neg (by omega),if_neg (by omega),f,LampStop.Carrier29.board,east]
    by_cases d : (i+1).toNat<span v
    · rw [if_pos d,if_neg (by omega),literalAt _ _ (by omega)]
      congr 1
      omega
    rw [if_neg d,if_pos (by omega)]
    congr 1
    omega

end Rule30.Succinct.Charge.Check
