import Rule30.GridRevisitVisitWritePersistent

namespace Rule30.Grid.Revisit.Visit.Duet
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

/-!
A two-write program. The first instruction is one of two masks,
the second one of ten. The whole first signal is independent of
the second instruction. Both can be selected before execution.
-/
abbrev Program := Fin 20
abbrev Selector := Fin 10

def choose (b : Bool) (v : Selector) : Program :=
  ⟨(if b then 10 else 0)+v.val,by split <;> omega⟩

def which (u : Program) : Bool := decide (10≤u.val)
def index (u : Program) : Selector := ⟨u.val%10,by omega⟩

theorem choices (b : Bool) (v : Selector) :
    which (choose b v)=b ∧ index (choose b v)=v := by
  decide +revert +kernel

def first (b : Bool) : Nat := if b then 10 else 1
def second (v : Selector) : Nat :=
  match v.val with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | _ => 15

def plate (u : Program) : List Bool :=
  match u.val with
  | 0 => parse "001000011111011111111100011000000100000000"
  | 1 => parse "000000001111011111111101100000111000000000"
  | 2 => parse "001001010001011111111001011000010100010000"
  | 3 => parse "001001010001011111100011000111100001010000"
  | 4 => parse "111111111011111111101110100100100100000"
  | 5 => parse "001001010001010011110111110000110100010000"
  | 6 => parse "000000001111011111111101010101000100000000"
  | 7 => parse "001001010001011111100011101000101100010000"
  | 8 => parse "001001010001011111100011000011110100100000"
  | 9 => parse "001000011111101101010011111101000000000000"
  | 10 => parse "000000100001011000011111001110010101101010"
  | 11 => parse "000000100001011111111000011110101000001010"
  | 12 => parse "000000001111011111111101010000000100110000"
  | 13 => parse "000000001111011000110101010111000110001010"
  | 14 => parse "001000011111011000111010001110000001001010"
  | 15 => parse "000000000000011001111101110111100000111010"
  | 16 => parse "111111111101010011101110001111001001010"
  | 17 => parse "111111111011111111101000011000000111010"
  | 18 => parse "111111111101101010110111110001001001010"
  | _ => parse "000011111101111110001111011011101101010"

def count (b : Bool) : Nat := if b then 38 else 37
def lead (b : Bool) : Trace :=
  if b then digits "202121220122" else digits "200212200020202021220012"

def later (u : Program) : Trace :=
  match u.val with
  | 0 => digits "120200212020212122202121212121212122121212"
  | 1 => digits "122012221200121212020202122220212012120012"
  | 2 => digits "120200212020202120122201220121220121212121"
  | 3 => digits "120021222120012120202021201220200212020202"
  | 4 => digits "121212121212121212121221200212121201220122"
  | 5 => digits "120200212020202120122201220121221212121201"
  | 6 => digits "122012221200121212020021202020001220021202"
  | 7 => digits "120200212020212121212121212012120020202020"
  | 8 => digits "121212121212121212122012201222021221201222"
  | 9 => digits "122012201212121201220212212000202012220122"
  | 10 => digits "012222202120122201212121212121212212020020"
  | 11 => digits "012222220122120021222201221201212121222212"
  | 12 => digits "012201220012120202122220122120021222201212"
  | 13 => digits "012222220122000202012221212121212200012200"
  | 14 => digits "012201220002122220212221212002122121212212"
  | 15 => digits "012201220012122202121212201212121221212121"
  | 16 => digits "012201212020012201222120012120202021212012"
  | 17 => digits "012201220012120002020212202020202001212012"
  | 18 => digits "012201212020020212122012201222222021212120"
  | _ => digits "012222202120122201220000202012222012220212"

def payload (u : Program) := lead (which u) ++ later u

theorem constants (u : Program) :
    width (plate u)=696 ∧ (later u).length=42 := by
  decide +revert +kernel

theorem length (b : Bool) : 12*count b+(lead b).length=468 := by
  decide +revert +kernel

end Rule30.Grid.Revisit.Visit.Duet
