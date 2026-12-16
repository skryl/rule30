import Rule30.HiddenTileHollyApexBankGate
import Rule30.HiddenTileHollyApexBankWrite

/-! The autonomous gate reuses the most recent answer immediately.
The correspondence with Bobbin's two-record emptiness predicate is
a truth-table equality. The nonlinear command is a different program
from the five-pop shift. -/
namespace Rule30.TagRelay.Apex.Bank.Gate
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Logic (pair)

variable {x : Row}

def tour (v : Nibble) : Nibble := [0,8,12,6,11,5,2,9,4,10,13,14,7,3,1,15][v.val]!
def successor (v : Nibble) : Nibble := if v=15 then 15 else ⟨(v.val+1)%15,by omega⟩

theorem orbit (v w : Nibble) :
    (tour v=tour w ↔ v=w) ∧ step (tour v)=tour (successor v) := by
  decide +revert +kernel

theorem cascade (p q : Bool) (g : Loaded x (label false false p q)) :
    Cells (row x 1) (label false p q (nand p q)) ∧
    Cells (row x 2) (label p q (nand p q) (nand q (nand p q))) ∧
    row x 2 (-365)=nand (row x 1 (-361)) (row x 1 (-365)) := by
  have f := measured g 1
  have e := measured g 2
  have h := (feedback g 1).2.2.2
  rw [show state (label false false p q) 1=label false p q (nand p q)
    by cases p <;> cases q <;> rfl] at f
  rw [show state (label false false p q) 2=label p q (nand p q) (nand q (nand p q))
    by cases p <;> cases q <;> rfl] at e
  refine ⟨f,e,?_⟩
  have z : row x 1 (-518)=false := f.1.trans (independent _ _ _ _).1
  rw [h,z]
  simp

theorem sourceNand (p q : Bool) (g : Loaded x (label false false p q)) :
    row x 1 (-365)=true ↔ ∃k,line source (pair p q) k=[] := by
  have r := (cascade p q g).1.2.2.2.1
  rw [r,(independent _ _ _ _).2.2.2]
  have e : nand p q=true ↔ ¬(p=true ∧ q=true) := by cases p <;> cases q <;> decide
  rw [e]
  constructor
  · intro h
    exact ⟨_,(ForwardLoom.Bobbin.Logic.exact p q _).mpr ⟨h,Nat.le_refl _⟩⟩
  rintro ⟨k,h⟩
  exact ((ForwardLoom.Bobbin.Logic.exact p q k).mp h).1

end Rule30.TagRelay.Apex.Bank.Gate
