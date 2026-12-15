import Rule30.TwoSixValveLearnPort

/-!
A permutation of the six digit symbols, preserving 6 and 7.
Every leading digit carries both counter predicates in separate
physical cells. Delayed pulses from the ordinary header compute
all update bits directly in the same alphabet.
-/
namespace Rule30.Two.Six.Valve.Dual
open ALU (Wire)

def symbol (d : Nat) := [4,3,0,5,2,1][d]?.getD d

def xorWire (d : Nat) : Wire := ⟨d,105⟩
def midWire (d : Nat) : Wire := ⟨d,162⟩
def topWire (d : Nat) : Wire := ⟨d,248⟩

def replaceLow (u : Bool) (d : Nat) := Log.triple u (d.testBit 1) (d.testBit 2)
def pair (d : Nat) (u : Bool) := Log.triple (d.testBit 0) u false

def parts (d e : Nat) :=
  let x := (xorWire d).value
  let z := replaceLow x e
  Log.triple x (midWire z).value (topWire z).value

def blend (d e : Nat) :=
  let y := (midWire e).value
  let z := (topWire e).value
  Log.triple (xorWire (pair d y)).value y z

def formula (mode : Mode) (a b c : Nat) :=
  match mode with
  | .stay => (ALU.copy b).value
  | .twice => parts a b
  | .third => parts b c
  | .triple => blend b a
  | .half => blend c b

private theorem table (d : Fin 6) :
    symbol d.val<6 ∧ (symbol d.val).testBit 0=decide (d.val%2≠0) ∧
    (symbol d.val).testBit 2=decide (d.val%3=0) ∧
    (ALU.copy d.val).value=d.val ∧
    ∀ x, replaceLow x d.val<6 ∧ pair d.val x<6 := by decide +revert +kernel

private theorem output (d e : Fin 6) :
    parts (symbol d.val) (symbol e.val)=symbol (2*(e.val%3)+d.val/3) ∧
    blend (symbol d.val) (symbol e.val)=symbol (3*(d.val%2)+e.val/2) := by
  decide +revert +kernel

variable {a b c : Nat}

theorem legal (h : a<6) : symbol a<6 := (table ⟨a,h⟩).1

theorem low (h : a<6) : (symbol a).testBit 0=decide (a%2≠0) := (table ⟨a,h⟩).2.1

theorem high (h : a<6) : (symbol a).testBit 2=decide (a%3=0) := (table ⟨a,h⟩).2.2.1

theorem valid (h : a<6) (x : Bool) : replaceLow x a<6 ∧ pair a x<6 :=
  (table ⟨a,h⟩).2.2.2.2 x

theorem arithmetic (mode : Mode) (u : a<6) (v : b<6) (w : c<6) :
    formula mode (symbol a) (symbol b) (symbol c)=symbol (gate mode a b c) := by
  cases mode with
  | stay => exact (table ⟨_,legal v⟩).2.2.2.1
  | twice => exact (output ⟨_,u⟩ ⟨_,v⟩).1
  | third => rw [gate,Nat.add_comm];exact (output ⟨_,v⟩ ⟨_,w⟩).1
  | triple => exact (output ⟨_,v⟩ ⟨_,u⟩).2
  | half => rw [gate,Nat.add_comm];exact (output ⟨_,w⟩ ⟨_,v⟩).2

end Rule30.Two.Six.Valve.Dual
