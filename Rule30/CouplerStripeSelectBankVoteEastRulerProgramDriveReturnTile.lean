import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnClock

/-! Thirty sites per address. Three consecutive sites contain
literal input bits. The remaining local encoding depends on
the inputs and local tag alone. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def selector (op c : Bool) := c ^^ !op

inductive Tag where
  | keep
  | low
  | high
  deriving DecidableEq

structure Entry where
  tag : Tag
  d : Bool
  z : Bool
  u : Bool
  deriving DecidableEq

def mask : Tag → Bool → Bool
  | .keep, _ => false
  | .low, b => !b
  | .high, b => b

def updateBit (r : Entry) (b : Bool) := r.d ^^ mask r.tag b

def integer : Tag → Bool → Bool → Bool → Nat
  | .keep,false,false,false => 0b011001011010011100000000111000
  | .keep,false,false,true => 0b011001011010011100111000000000
  | .keep,false,true,false => 0b010011000101001001000111000010
  | .keep,false,true,true => 0b010011000101001001110100010000
  | .keep,true,false,false => 0b010011100100111010011101101000
  | .keep,true,false,true => 0b010011001010001110111010000010
  | .keep,true,true,false => 0b001101011100100111011001000010
  | .keep,true,true,true => 0b001000110000001011100001110010
  | .low,false,false,false => 0b011101000100011000001010000010
  | .low,false,false,true => 0b011101000100011000100100010000
  | .low,false,true,false => 0b011000000001000001001101010010
  | .low,false,true,true => 0b011101000110100001101000000010
  | .low,true,false,false => 0b011010100010011010010010010010
  | .low,true,false,true => 0b011010100010011010111010000010
  | .low,true,true,false => 0b011001011001010011010010000000
  | .low,true,true,true => 0b011001011001010011101100101101
  | .high,false,false,false => 0b011101001110011000010111000000
  | .high,false,false,true => 0b011101001110011000101101010010
  | .high,false,true,false => 0b010000000010000001001101010000
  | .high,false,true,true => 0b010000000010000001101010000010
  | .high,true,false,false => 0b010001001001110010010010000010
  | .high,true,false,true => 0b010001110010011010111010000000
  | .high,true,true,false => 0b011000101101000011010111000000
  | .high,true,true,true => 0b011000101101000011101101010010

def tile (r : Entry) := bits 30 (integer r.tag r.d r.z r.u)
def header := bits 10 0b0010000010

@[simp] theorem tileLength (r : Entry) : (tile r).length=30 := length ..
@[simp] theorem headerLength : header.length=10 := length ..

def port (b : Bool) : List Pin :=
  if b then [⟨true,true⟩,⟨false,true⟩,⟨true,true⟩,⟨false,true⟩,⟨true,true⟩,⟨false,true⟩]
  else [⟨true,true⟩,⟨true,true⟩,⟨false,true⟩,⟨false,false⟩,⟨true,true⟩,⟨true,true⟩]

theorem release (op c : Bool) :
    scan (scan (List.replicate 6 blank) (bits 17 (panel op c))) header=
      port (selector op c) := by
  decide +revert +kernel

theorem literal (r : Entry) :
    (tile r)[16]'(by simp)=r.d ∧ (tile r)[17]'(by simp)=r.z ∧
    (tile r)[18]'(by simp)=r.u := by
  rcases r with ⟨k,d,z,u⟩
  cases k <;> decide +revert +kernel

theorem relay (r : Entry) (b : Bool) :
    scan (port b) (tile r)=port b := by
  rcases r with ⟨k,d,z,u⟩
  cases k <;> decide +revert +kernel

theorem localRead (r : Entry) (b : Bool) :
    let value := fun i => sample (scan (port b) ((tile r).take i)) 5
    value 16=false ∧ value 17=updateBit r b ∧ value 18=r.z ∧ value 19=r.u := by
  rcases r with ⟨k,d,z,u⟩
  cases k <;> decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
