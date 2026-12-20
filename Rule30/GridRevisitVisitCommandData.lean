import Rule30.GridRevisitVisitLogicTrial

/-!
The instruction occupies 252 cells for all sixteen truth tables.
Every plate sends 13 clock periods and then a common high register.
Its own 29-trit continuation controls the third digit of the live count.
-/
namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

abbrev Opcode := Fin 16

def plate (u : Opcode) : List Bool :=
  match u.val with
  | 0 => parse "010011100100110"
  | 1 => parse "011000000011111"
  | 2 => parse "010011110101000"
  | 3 => parse "011111100000010"
  | 4 => parse "000010100111011"
  | 5 => parse "011000110000111"
  | 6 => parse "000011000111110"
  | 7 => parse "010011101000110"
  | 8 => parse "000010100110111"
  | 9 => parse "011000111010001"
  | 10 => parse "011000111100010"
  | 11 => parse "011000111011000"
  | 12 => parse "011000100011110"
  | 13 => parse "111110001010000"
  | 14 => parse "010011110110000"
  | _ => parse "010011101000101"

def payload (u : Opcode) : Trace :=
  match u.val with
  | 0 => digits "20201220002122121212122012201"
  | 1 => digits "20122202001212020012120020202"
  | 2 => digits "20202122002120202121212020021"
  | 3 => digits "20201220000121202020202120021"
  | 4 => digits "20122202012201212212121212121"
  | 5 => digits "20122202001212020212012121212"
  | 6 => digits "20201220002122120122012122012"
  | 7 => digits "20201220002122120021221201212"
  | 8 => digits "20122202001212020212122120200"
  | 9 => digits "20122212121212120200012200212"
  | 10 => digits "20201220000121200212212020012"
  | 11 => digits "20202122002120202122202122120"
  | 12 => digits "20201220002122120122202122120"
  | 13 => digits "20202122001212002122212001212"
  | 14 => digits "20202122001212121212120021221"
  | _ => digits "20122212002122202122020202122"

theorem widths (u : Opcode) : width (plate u)=252 ∧ (payload u).length=29 := by
  decide +revert +kernel

end Rule30.Grid.Revisit.Visit.Command
