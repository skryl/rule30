import Rule30.DoubleRelayBobbinDiagonalValid
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! Two concrete eight-phase tables and their moving observers inherit
the diagonal obstruction on the valid subfamily of number inputs. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Track
set_option Elab.async false

def binary (n : Nat) :=
  Halts CTS.next CTS.halted (CTS.initial Fixed.source (Fixed.tape n))

def binaryRow (n : Nat) := Fixed.report (Fixed.encoding.row (Fixed.tape n))

def twin (n : Nat) := Halts CTS.next CTS.halted
  (CTS.initial Twin.Fixed.program (Twin.input Universal.program (Fixed.start n)))

def twinRow (n : Nat) := Twin.Fixed.report
  ((Rotor.Front.Pair.Compass.Queue.code Twin.Fixed.program).row
    (Twin.input Universal.program (Fixed.start n)))

theorem binaryModel : Models binary := fun _ p s => Fixed.correct p s
theorem binaryRowModel : Models binaryRow := fun _ p s => Fixed.moving p s
theorem twinModel : Models twin := fun _ p s => Twin.Fixed.correct p s
theorem twinRowModel : Models twinRow := fun _ p s => Twin.Fixed.moving p s

theorem track {m : Nat} (d : Fin m → Two.Instr (Fin m)) (e : Fin m) (a : Answer m) :
    Obstruction d e a binary ∧ Obstruction d e a binaryRow ∧
    Obstruction d e a twin ∧ Obstruction d e a twinRow :=
  ⟨modelObstruction d e a binaryModel,modelObstruction d e a binaryRowModel,
    modelObstruction d e a twinModel,modelObstruction d e a twinRowModel⟩

end Rule30.DoubleRelay.Bobbin.Diagonal
