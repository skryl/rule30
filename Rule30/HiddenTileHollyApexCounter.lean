import Rule30.HiddenTileHollyApexFlag
import Rule30.HiddenTileIvyTape

/-! One selected appendant followed by twelve empty appendants.
Values 0 to 11 use unary queues, with one extra zero-headed word for
an overflow and a separate empty queue. At every step label 14 means
zero at the head. Label 15 means empty, leaving 13 free for a quiet
pending alarm. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word takeOne)

abbrev Op := Fin 3
abbrev Active := Fin 14
abbrev Feed := Nat → Op
abbrev Mask := Nat → Bool
def ones (j : Nat) := List.replicate j true
def marked (j : Nat) := ones j ++ (false :: ones 12)
def letter (o : Op) := if o=0 then ones 12 else marked (o.val-1)
def tape (r : Active) := if r=13 then [] else if r=12 then marked 0 else ones (r.val+1)
def record (r : Active) : Nibble := if r.val<12 then ⟨r.val,by omega⟩ else ⟨r.val+2,by omega⟩
def follow (o : Op) (r : Active) : Active :=
  if r.val≥12 ∨ r.val+o.val=0 then 13 else ⟨(r.val+o.val-1)%14,by omega⟩
def select (o : Op) (v : Nibble) : Nibble :=
  if v=15 then 15 else if v=14 then 11 else if o=0 then ⟨(v.val+11)%13,by omega⟩
  else if v.val+o.val=1 then 14 else if v.val+o.val=2 then 12
  else ⟨(v.val+o.val-3),by omega⟩
def pop (o : Op) (v : Nibble) : Nibble :=
  if v=15 then 15 else if v=14 then 11 else if v=0 then 12
  else if v=12 ∧ o≠0 then 14 else ⟨v.val-1,by omega⟩
def finish (v : Nibble) : Nibble :=
  if v=15 ∨ v=0 then 15 else if v=14 then 11 else if v=12 then 14 else ⟨v.val-1,by omega⟩

def stage (o : Op) (r : Active) : Nat → Nibble
  | 0 => record r
  | 1 => select o (record r)
  | t+2 => pop o (stage o r (t+1))
def content (o : Op) (r : Active) (t : Nat) :=
  if t=0 then tape r else (takeOne (letter o) (tape r)).drop (t-1)
def readWord (o : Op) (t : Nat) (v : Nibble) :=
  if v=15 ∨ v=13 then [] else if v=14 then marked 0
  else if t=0 then ones (v.val+1)
  else if o=0 then ones (if v.val+t<12 then v.val+14 else v.val+1)
  else if v=12 then marked 1 else if v.val+t<12 then marked (v.val+2)
  else ones (v.val+1)

def state (f : Feed) (r : Active) : Nat → Active
  | 0 => r
  | n+1 => follow (f n) (state f r n)
def position (f : Feed) (r : Active) (k : Nat) :=
  stage (f (k/13)) (state f r (k/13)) (k%13)
def queue (f : Feed) (r : Active) (k : Nat) :=
  content (f (k/13)) (state f r (k/13)) (k%13)
def instruction (f : Feed) (k : Nat) := if k%13=0 then letter (f (k/13)) else []
def table (f : Feed) (k : Nat) : Nibble → Nibble :=
  if k%13=0 then select (f (k/13)) else if k%13=12 then finish else pop (f (k/13))

set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

theorem checked (o : Op) (a : Active) (u : Fin 13) :
    readWord o u.val (stage o a u.val)=content o a u.val ∧
    (stage o a u.val=15 ↔ content o a u.val=[]) ∧
    (stage o a u.val=14 ↔ (content o a u.val).head?=some false) ∧
    stage o a u.val≠13 ∧ (content o a u.val).length≤25 := by
  decide +revert +kernel

theorem closes (o : Op) (r : Active) :
    finish (stage o r 12)=record (follow o r) ∧
    tape (follow o r)=takeOne [] (content o r 12) := by decide +revert +kernel

end Rule30.TagRelay.Apex.Repeater
