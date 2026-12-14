import Rule30.Forward
import Rule30.NorSweep

/-!
Every 312-tick instruction contains two NOR commands at different
right-moving addresses. The commands begin with opposite values.
The first answer controls the second command. The second answer
is the operand of the instruction, including after both answers
are changed independently.
-/
namespace Rule30.NorPacket
open Packet Plan.Packed Stride Forward Forward.Cert

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def k10 (x : Bool) := if x then 903 else 902
def k37 (a : Bool) := if a then 863 else 864

def p9 := parse "333"
def p10 (x : Bool) := parse (if x then "3133" else "131311")
def p36 (x a : Bool) :=
  parse (if x then if a then "33311131113131" else "33311311131311"
    else if a then "33331111113131" else "13113331131311")
def p37 (x a : Bool) :=
  parse (if x then if a then "3331113111333" else "3331131113133"
    else if a then "3333111111333" else "1311333113133")
def p312 := [false,false] ++ List.replicate 91 true

theorem times (x a : Bool) :
    elapsed p9 = 9 ∧ elapsed (p10 x) = 10 ∧ elapsed (p36 x a) = 26 ∧
    elapsed (p37 x a) = 27 ∧ elapsed p312 = 275 := by
  decide +revert +kernel

def t9 (d c : Op) (x : Bool) := evolve (strip d c x) 9
def t10 (d c : Op) (x a : Bool) := edit (evolve (strip d c x) 10) 898 a
def t36 (d c : Op) (x a : Bool) := evolve (t10 d c x a) 26
def t37 (d c : Op) (x a b : Bool) := edit (evolve (t10 d c x a) 27) 857 b

abbrev triple (w k : Nat) (x : Bool) :=
  w.testBit k = true ∧ w.testBit (k+1) = !x ∧ w.testBit (k+2) = false

theorem start (d c : Op) (x : Bool) :
    (strip d c x).testBit 899 = false ∧ (strip d c x).testBit 858 = true ∧
    checkSteps (t9 d c x) 901 916 (strip d c x) p9 = true ∧
    triple (t9 d c x) 898 x ∧
    checkSteps (evolve (strip d c x) 10) (k10 x) 916 (strip d c x) (p10 x) = true := by
  decide +revert +kernel

theorem middle (d c : Op) (x a : Bool) :
    checkSteps (t36 d c x a) 860 (k10 x) (t10 d c x a) (p36 x a) = true ∧
    triple (t36 d c x a) 857 a ∧
    checkSteps (evolve (t10 d c x a) 27) (k37 a) (k10 x) (t10 d c x a) (p37 x a) = true := by
  decide +revert +kernel

theorem finish (d c : Op) (x a b : Bool) :
    checkSteps (answer d c b) 460 (k37 a) (t37 d c x a b) p312 = true := by
  decide +revert +kernel

theorem controls (d c : Op) (x a b : Bool) :
    (t10 d c x a).testBit 897 = false ∧ (t10 d c x a).testBit 898 = a ∧
    (t10 d c x a).testBit 899 = x ∧
    (t37 d c x a b).testBit 856 = false ∧ (t37 d c x a b).testBit 857 = b ∧
    (t37 d c x a b).testBit 858 = !a := by
  decide +revert +kernel

end Rule30.NorPacket
