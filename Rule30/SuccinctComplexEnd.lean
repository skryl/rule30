import Rule30.SuccinctComplexInstall
import Rule30.SuccinctComplexCost

/-!
A NOR circuit generates the active octets. The orbit computes the
ordered product itself. The supplied words print all raw cells, and
the observation time and site depend only on input and gate counts.
-/
namespace Rule30.Succinct.Complex.Nor
open Complexity Complexity.Packed Complexity.Packed.Binary
open Symbolic (Move play)
open Pulse.Five (Formula)
set_option maxHeartbeats 2600000
set_option Elab.async false
attribute [local irreducible] Rule30.run

def encode (m : Nat) (p : Program) (o : Nat) :=
  Sheet.code (Sheet.sheet true (table m p o)) (Sheet.sheet false (samples m p o))

def records (m g : Nat) := (2^m+1)*(4^m*(16^g*2))

theorem cells (m : Nat) (p : Program) (o : Nat) :
    (table m p o).width=records m p.length := by
  rw [tableSize,stride,space]
  rfl

theorem codeSize (m : Nat) (p : Program) (o : Nat) :
    (encode m p o).length≤287580*cost m p.length+19360 := by
  have h := quadratic m p o
  exact Nat.le_trans (Sheet.linear _ _) (by omega)

theorem selected (m : Nat) (p : Program) (o : Nat) :
    Sheet.stream (table m p o) (samples m p o)=rows m p o := sampled m p o

theorem physical (m : Nat) (p : Program) (o : Nat)
    {w : List Balanced.Op} {b : Bool} (a : rows m p o=letters w) (g : Holds w b) :
    run (Sheet.machine.explicit.row (encode m p o)) (Sheet.tick (records m p.length))
      (Sheet.site (records m p.length))=b := by
  rw [encode,Sheet.loaded,←cells m p o]
  exact Sheet.result _ _ (alignment m p o) ((selected m p o).trans a) g

theorem quantified {α : Type} [DecidableEq α] (f : Formula α)
    (qs : List (Move α)) (k m : Nat) (p : Program) (o : Nat)
    (a : rows m p o=letters (Bottom.tape f k qs)) :
    run (Sheet.machine.explicit.row (encode m p o)) (Sheet.tick (records m p.length))
      (Sheet.site (records m p.length))=play f.eval qs (fun _=>false) := by
  have g : Holds (Low.strip f qs) (play f.eval qs (fun _=>false)) :=
    (Low.sheetGood f).full qs ⟨_,Low.sheetSize f⟩ (fun _=>false)
  exact physical m p o a (padded g (Bottom.preserve _ _ _ _))

/-- The offset for truth-table sampling is independent of the wiring
and the choice of output. -/
def blankIndex : Nat → Nat
  | 0 => 1
  | g+1 => 4*(16^g*2)+blankIndex g

theorem noInputs (p : Program) (o : Nat) : index p o []=blankIndex p.length := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    change digit (missing []) g * cap p + index p o []=_
    rw [show digit (missing []) g=4 by simp [digit,missing,read],space,ih]
    rfl

theorem offset (m : Nat) (p : Program) (o : Nat) :
    start m p o=bias m*(16^p.length*2)+blankIndex p.length := by
  rw [start,loc,Nat.zero_add,space,noInputs]

theorem single (p : Program) (o : Nat) :
    (logic o p 0).bit (blankIndex p.length)=eval p o [] := by
  rw [←noInputs p o]
  exact accessible _ _ []

end Rule30.Succinct.Complex.Nor
