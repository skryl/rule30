import Rule30.SuccinctComplexStation
import Rule30.SuccinctComplexCompiled

/-!
One complete pair of compact binary sheets per quantified formula.
The observation asks which of two sixteen-bit words appears first,
without supplying a time or moving the window. The statement also
identifies the next raw physical bit. Later matches are unrestricted.
-/
namespace Rule30.Succinct.Complex.Report
open Complexity Complexity.Packed
open Binary.Patch.Race (Decides)
open Symbolic (Move play)
open Pulse.Five (Formula)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5200
set_option Elab.async false
attribute [local irreducible] Rule30.run

def encode (m : Nat) (p : Nor.Program) (o : Nat) :=
  binary (Nor.table m p o) (Nor.samples m p o)

theorem codeSize (m : Nat) (p : Nor.Program) (o : Nat) :
    (encode m p o).length≤287580*Nor.cost m p.length+62400+2*Nor.exp m p.length := by
  have e : (Nor.table m p o).width≤2^Nor.exp m p.length := by
    rw [Nor.table,Nor.size]
    exact Nor.limit m p
  have g := Nor.quadratic m p o
  exact Nat.le_trans (budget _ _ e) (by omega)

theorem formula {α : Type} [DecidableEq α] (f : Formula α)
    (qs : List (Move α)) (k m : Nat) (p : Nor.Program) (o : Nat)
    (a : Nor.rows m p o=letters (Binary.Bottom.tape f k qs)) :
    Decides (machine.explicit.row (encode m p o)) (play f.eval qs (fun _=>false)) := by
  have g : Holds (Low.strip f qs) (play f.eval qs (fun _=>false)) :=
    (Low.sheetGood f).full qs ⟨_,Low.sheetSize f⟩ (fun _=>false)
  exact result _ _ (Nor.alignment m p o) ((Nor.selected m p o).trans a)
    (Binary.padded g (Binary.Bottom.preserve _ _ _ _))

open Nor.QBF (bits program output slots)
variable {n : Nat} (f : Formula (Fin n)) (q : List (Move (Fin n)))

def compile := encode (bits f q) (program f q) (output f q)

theorem compact :
    (compile f q).length≤287580*Nor.cost (bits f q) (Nor.QBF.size f q)+62400+
      2*Nor.exp (bits f q) (Nor.QBF.size f q) := by
  rw [compile,←Nor.QBF.gateCount]
  exact codeSize _ _ _

theorem correct :
    Decides (machine.explicit.row (compile f q)) (play f.eval q (fun _=>false)) :=
  formula f q (slots f) _ _ _ (Nor.QBF.printed f q)

end Rule30.Succinct.Complex.Report
