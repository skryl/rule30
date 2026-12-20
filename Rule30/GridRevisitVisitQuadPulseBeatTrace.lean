import Rule30.GridRevisitVisitQuadPulseBeatGate

/-!
The same receiver handles either single-site intervention and all natural visits. Four overlapping time certificates advance the trit history through the 61-cell strip.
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

namespace Quad.Pulse.Beat.Divider
open Twin.Stage
open Field.Link

def s1 (v b c : Bool) := digits (
  if v then (if b then (if c then "200212020212221200" else "20021202020012200212")
     else "200212020201222020")
  else (if b then "2002120202020202020"
     else if c then "20021202020202020202" else "2002120202012201220"))

def s2 (v b c : Bool) := digits (
  if v then (if b then (if c then "212121202000122002121212220" else "21212120200012200212012121212")
     else "21212120200012200212120021212")
  else (if b then "21212120200012200212012121212202"
     else if c then "2121212020001220021201212121220202" else "2121212020001220021212121200"))

def s3 (v b c : Bool) := digits (
  if v then (if b then (if c then "0122012121202002020202020200121202020" else "0122012121202002020202020200020202120122")
     else "0122012121202002020202020200121200021222")
  else (if b then "01220121212020020202020202000202021201220122"
     else if c then "012201212120200202020202020002020212012201222" else "01220121212020020202020202001212020202"))

theorem check1 (v b c : Bool) (l : v=b ∨ c=false) :
    examine 14 ((gate b c) >>> 0) [] (tail v)
      (s1 v b c)=true := by
  cases v <;> cases b <;> cases c <;> first | contradiction | decide +kernel | simp at l

theorem check2 (v b c : Bool) (l : v=b ∨ c=false) :
    examine 12 ((gate b c) >>> 16) [] (s1 v b c)
      (s2 v b c)=true := by
  cases v <;> cases b <;> cases c <;> first | contradiction | decide +kernel | simp at l

theorem check3 (v b c : Bool) (l : v=b ∨ c=false) :
    examine 13 ((gate b c) >>> 30) [] (s2 v b c)
      (s3 v b c)=true := by
  cases v <;> cases b <;> cases c <;> first | contradiction | decide +kernel | simp at l

theorem check4 (v b c : Bool) (l : v=b ∨ c=false) :
    examine 14 ((gate b c) >>> 45) [] (s3 v b c)
      (rest.reverse ++ Field.register ((!b) ^^ c))=true := by
  cases v <;> cases b <;> cases c <;> first | contradiction | decide +kernel | simp at l

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
