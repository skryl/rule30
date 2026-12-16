import Rule30.HiddenTileHollySixteenTenTagQuadGate
import Rule30.HiddenTileHollySixteenTenLast

/-! A four-value counter uses one selected appendant and four
empty appendants per request. The six active words have fixed
codes. During forced pops the decoding can depend on the
preloaded appendant and the cursor within the request. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
open Ivy.Fifo (Word takeOne line)

abbrev Feed := Nat → Op
def tape (i : Active) := bits (["","01111","1","11","111","1111"][i.val]!)
def follow (o : Op) (r : Active) : Active :=
  ([[0,0,0,2,3,4],[0,0,2,3,4,5],[0,0,3,4,5,1]][o.val]!)[r.val]!
def stage (o : Op) (r : Active) : Nat → State
  | 0 => record r
  | 1 => output o r
  | t+2 => Ten.arrive (stage o r (t+1))
def content (o : Op) (r : Active) (t : Nat) :=
  if t=0 then tape r else (takeOne (letter o) (tape r)).drop (t-1)
def clue (o : Op) (t : Nat) (i : State) : Active :=
  ((List.finRange 6).find? fun r => stage o r t == i).getD 0
def readWord (o : Op) (t : Nat) (i : State) := content o (clue o t i) t
def state (f : Feed) (r : Active) : Nat → Active
  | 0 => r
  | n+1 => follow (f n) (state f r n)
def position (f : Feed) (r : Active) (n : Nat) :=
  stage (f (n/5)) (state f r (n/5)) (n%5)
def queue (f : Feed) (r : Active) (n : Nat) :=
  content (f (n/5)) (state f r (n/5)) (n%5)
def instruction (f : Feed) (n : Nat) := if n%5=0 then letter (f (n/5)) else []

set_option maxRecDepth 4500
set_option maxHeartbeats 6000000

theorem decode (f : Feed) (r : Active) (n : Nat) :
    readWord (f (n/5)) (n%5) (position f r n)=queue f r n := by
  have t : ∀o : Op,∀a : Active,∀u : Fin 5,
    readWord o u.val (stage o a u.val)=content o a u.val := by decide +kernel
  exact t _ _ ⟨n%5,by omega⟩

theorem empty (f : Feed) (r : Active) (n : Nat) :
    position f r n=0 ↔ queue f r n=[] := by
  have t : ∀o : Op,∀a : Active,∀u : Fin 5,
    stage o a u.val=0 ↔ content o a u.val=[] := by decide +kernel
  exact t _ _ ⟨n%5,by omega⟩

theorem bounded (f : Feed) (r : Active) (n : Nat) : (queue f r n).length≤9 := by
  have t : ∀o : Op,∀a : Active,∀u : Fin 5,(content o a u.val).length≤9 := by decide +kernel
  exact t _ _ ⟨n%5,by omega⟩

theorem next (f : Feed) (r : Active) (n : Nat) :
    queue f r (n+1)=takeOne (instruction f n) (queue f r n) := by
  rw [queue,queue,instruction]
  by_cases b : n%5=4
  · rw [if_neg (by omega),show (n+1)%5=0 by omega,show (n+1)/5=n/5+1 by omega,
      state,b,content,if_pos rfl]
    exact (by decide +kernel : ∀o : Op,∀a : Active,
      tape (follow o a)=takeOne [] (content o a 4)) _ _
  rw [show (n+1)/5=n/5 by omega,show (n+1)%5=n%5+1 by omega]
  exact (by decide +kernel : ∀o : Op,∀a : Active,∀t : Fin 4,
    content o a (t.val+1)=takeOne (if t.val=0 then letter o else []) (content o a t.val)) _ _
      ⟨n%5,by omega⟩

theorem simulates {f : Feed} (p : CTS.Program) (g : ∀k,Ivy.Fifo.table p k=instruction f k)
    (r : Active) (n : Nat) : queue f r n=line p (tape r) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next,ih,Ivy.Fifo.tick,g]

theorem closes (o : Op) (r : Active) :
    Last.arrive (stage o r 4)=record (follow o r) := by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
