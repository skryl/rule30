import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnFast

/-! An immediate instruction with one freely loaded literal.
Holding the opcode fixed, the two 48-site words differ only on
site 17. There is no additional copy of the operand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive Op where
  | orGate
  | orNot
  | xorGate
  | xorNot
  deriving DecidableEq

structure Inst where
  op : Op
  bit : Bool
  deriving DecidableEq

def apply (a : Bool) (r : Inst) :=
  match r.op with
  | .orGate => a || r.bit
  | .orNot => !a || r.bit
  | .xorGate => r.bit ^^ a
  | .xorNot => r.bit ^^ !a

def spec (r : Inst) : Order :=
  match r.op with
  | .orGate => ⟨⟨.high,false,r.bit,false⟩,.branch⟩
  | .orNot => ⟨⟨.high,true,r.bit,false⟩,.branch⟩
  | .xorGate => ⟨⟨.low,true,r.bit,false⟩,.sum⟩
  | .xorNot => ⟨⟨.high,true,r.bit,false⟩,.sum⟩

def head (g : Op) := bits 17 (match g with
  | .orGate => 0b00100011101101000
  | .orNot => 0b00110010010001101
  | .xorGate => 0b00111000001100101
  | .xorNot => 0b01100001001100101)

def tail (g : Op) := bits 30 (match g with
  | .orGate | .orNot => 0b000110010000000010011101000111
  | .xorGate | .xorNot => 0b001001110100000100011001000000)

def word (r : Inst) := head r.op ++ [r.bit] ++ tail r.op

@[simp] theorem headLength (g : Op) : (head g).length=17 := length ..
@[simp] theorem tailLength (g : Op) : (tail g).length=30 := length ..
@[simp] theorem wordLength (r : Inst) : (word r).length=48 := by simp [word]

theorem function (r : Inst) (a : Bool) : forward a (spec r)=apply a r := by
  rcases r with ⟨op,b⟩
  cases op <;> decide +revert +kernel

theorem literal (r : Inst) :
    (word r)[16]'(by simp)=(spec r).entry.d ∧
    (word r)[17]'(by simp)=(spec r).entry.z ∧
    (word r)[18]'(by simp)=(spec r).entry.u := by
  rcases r with ⟨op,b⟩
  cases op <;> decide +revert +kernel

theorem read (r : Inst) (a : Bool) :
    let value := fun i => sample (scan (port a) ((word r).take i)) 5
    value 16=false ∧ value 17=updateBit (spec r).entry a ∧
    value 18=(spec r).entry.z ∧ value 19=(spec r).entry.u := by
  rcases r with ⟨op,b⟩
  cases op <;> decide +revert +kernel

theorem next (r : Inst) (a : Bool) : scan (port a) (word r)=port (apply a r) := by
  rcases r with ⟨op,b⟩
  cases op <;> decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
