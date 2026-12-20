import Rule30.GridRevisitMajorityTrailReset

/-!
The three bits are ordered oldest first. A plain push retains two. Feedback turns a live 010 pattern into both a new oldest bit and a pulse, retains the newest in negative polarity and receives a fresh bit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

namespace Rotor
abbrev Triple := Bool × Bool × Bool

def stage : Bool → List Tile
  | false => [1,0,4,1,0,2,2]
  | true => [1,0,4,1,0,2,1,0]

def fold : List Tile := [0,3,3,1,4,1,1,3,1,1,0,0,0,0,0]

def next (q : Triple) (z : Bool) : Triple := (q.2.1,q.2.2,z)
def update (h x y : Bool) := x && (!h || y)
def result (q : Triple) : Field.Pair.Bits :=
  let a := update q.1 q.2.1 q.2.2
  (a == q.2.2, a)
def recover (p : Field.Pair.Bits) : Field.Pair.Bits := (p.2,p.1 == p.2)

theorem original (h x y : Bool) : recover (result (h,x,y))=(update h x y,y) := by
  cases h <;> cases x <;> cases y <;> decide

theorem width (z : Bool) : span (stage z)=198 := by cases z <;> rfl
theorem fold_width : span fold=390 := rfl

def tripleCode : Triple → Trace
  | (false,false,false) => digits "200122012201221212002122021220"
  | (false,false,true) => digits "202121212121212121200012121220"
  | (false,true,false) => digits "20020200212200020212212121221200212"
  | (false,true,true) => digits "20021220021221212201222120021201212"
  | (true,false,false) => digits "200122012201221212002121221201212"
  | (true,false,true) => digits "20212121212121212120001220002020"
  | (true,true,false) => digits "200202002122001212201220122020"
  | (true,true,true) => digits "20021220021221200020201221212202"

def dualCode : Field.Pair.Bits → Trace
  | (false,false) => digits "20012201220122121200212"
  | (false,true) => digits "2021212121212121212000"
  | (true,false) => digits "2002020021220002021221212"
  | (true,true) => digits "20021220021221212201222120"

def feedback : Bool → List Tile
  | false => [0,3,3,1,4,3,3,2,2,4,0,2,2]
  | true => [0,3,3,1,4,3,3,2,2,4,0,2,1,0]

def guard (q : Triple) := !q.1 && q.2.1 && !q.2.2
def revise (q : Triple) (z : Bool) : Triple := (!q.2.2 && !guard q,!q.2.2,z)

theorem feedback_width (z : Bool) : span (feedback z)=500 := by cases z <;> rfl

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
