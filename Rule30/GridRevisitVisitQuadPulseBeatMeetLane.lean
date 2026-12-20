import Rule30.GridRevisitVisitQuadPulseBeatMeetLinked
import Rule30.BobbinRelayRailTwentyThreeParallelSocket

/-!
A common 126-ray corridor extracts the raw conjunction. All 104 preceding trits agree exactly, including under a one-cell edit to the gate. The next trit reports the assigned value.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Twin.Stage

def past (b : Bool) := digits (if b then "2122012121212220202121212121221212201220"
  else "2212121222202121220012201220212202020202")
def contact (b z : Bool) := [triple b z,triple (!b) (!z)]
def signal (b z : Bool) := past b ++ contact b z
def word : Nat := 0x36b1901e312f4e630e83c9c82adb6f
def common := digits
  "00002020122012201220122012221200212201212120021220212121212121212121221200212212002120121212122202121212"
def finish (z : Bool) := [triple true z, if z then cold else hot, if z then warm else cold]
def path (z : Bool) := common++finish z

theorem check (b z : Bool) :
    examine 124 word [] (signal b z) (path z)=true := by
  cases b <;> cases z <;> decide +kernel

theorem gate (b a : Bool) :
    examine 29 (Toggle.word b) [] (trigger a) (past b)=true := by
  cases b <;> cases a <;> decide +kernel

def pilot := common.take 40
def after := common.drop 40
def phase (b : Bool) := Repeat.manyBits (past b).reverse word
def later (z : Bool) := after++finish z

theorem pilot_ok (b : Bool) : examine 124 word [] (past b) pilot=true := by
  cases b <;> decide +kernel

theorem free_okay (b z : Bool) :
    let x := phase b
    let y := Repeat.nextBits (triple b z) x
    let v := Repeat.nextBits (triple (!b) (!z)) y
    readEnd 124 x=hot ∧ readEnd 124 y=warm ∧
      free 124 (Range.pack v 124) ((later z).drop 2)=true := by
  cases b <;> cases z <;> decide +kernel

theorem rawGate (a b : Bool) :
    let q := computed (trigger a) 40 (Toggle.word b)
    q.testBit 28=true ∧ q.testBit 29=b ∧ q.testBit 30=(a && b) := by
  cases a <;> cases b <;> decide +kernel

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
