import Rule30.GridRevisitVisitQuadPulseUse

/-!
The raw gate with C=0, D=1, E=0 admits one common 30-ray extension. After the 58 common trits at its western boundary the first phase separates the three cases of the AND truth table.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Route

def t1 (h : Bool) := digits (if h then "22202122120002122120200202001220122"
  else "2220212212000212212020021220202")

def t2 (h : Bool) := digits (if h then "22001220122012201212122012201220122012201220"
  else "22001220122012201212122012201220121212020")

def t3 (h : Bool) := digits (if h then "21212121212221212200020201220212201220000121202020202"
  else "21212121212221212200020201220212201220000212201220")

def t4 (h b : Bool) := digits (
  if b then (if h then "12121201212120202122120200202122120121212020012121220002020202"
    else "1212120121212020212212020020212212012121202001220021201222")
  else (if h then "1212200020201220200122012202021212221212002122120121220001220"
    else "121220002020122020012201220202121222121200212212121212120"))

def t5 (h b : Bool) := digits (
  if b then (if h then "12220212212120202020202021222020212121212122021220121212122202021212212"
    else "1222021221212020202020202122202021212121212202122012120200212002122")
  else (if h then "1222021221212020202020202121221201212020201220122002121221212122121212"
    else "1222021221212020202020202121221201212020201220122002120200002020122"))

def t6 (h b : Bool) := digits (
  if b then (if h then "01220002020021221212201220202120121212122012220121212122221200021221212212012202"
    else "0122000202002122121220122020212012121212201222012121212222120012122202121212")
  else (if h then "01220002020021221212201220202120121212122012122012200121200021221200012120202"
    else "0122000202002122121220122020212012121212201212201220012120002122120002122202"))

def prior := (digits "0212122120020202012212122120012122121212120020201220122012").reverse
def mark (h b : Bool) := digits (if b then (if h then "2012121220001220"
  else "2012121221") else "201220021221201")
def t7 (h b : Bool) := prior.reverse ++ mark h b

def tile (b : Bool) := if b then 0x526 else 0x426

theorem check1 (h : Bool) : examine 4 0x21 [] (edge h) (t1 h)=true := by
  cases h <;> decide +kernel

theorem check2 (h : Bool) : examine 10 0x938 [] (t1 h) (t2 h)=true := by
  cases h <;> decide +kernel

theorem check3 (h : Bool) : examine 10 0xb1c [] (t2 h) (t3 h)=true := by
  cases h <;> decide +kernel

theorem check4 (h b : Bool) : examine 10 (tile b) [] (t3 h) (t4 h b)=true := by
  cases h <;> cases b <;> decide +kernel

theorem check5 (h b : Bool) : examine 10 0x7be [] (t4 h b) (t5 h b)=true := by
  cases h <;> cases b <;> decide +kernel

theorem check6 (h b : Bool) : examine 10 0x147 [] (t5 h b) (t6 h b)=true := by
  cases h <;> cases b <;> decide +kernel

theorem check7 (h b : Bool) : examine 4 0xf [] (t6 h b) (t7 h b)=true := by
  cases h <;> cases b <;> decide +kernel

end Quad.Pulse.Route

end Rule30.Grid.Revisit.Visit
