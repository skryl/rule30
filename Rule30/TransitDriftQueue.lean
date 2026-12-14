import Rule30.TransitDriftQueueFront

/-!
On every fixed walk strictly inside both characteristic directions,
each single-cell target bit appears on some nonhalting Queue input.
Only five specified nonhalting words are used.
-/
namespace Rule30.Transit.Drift.Binary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (repeatOne stamp)
open Queue.Alarm (seed seed_bit stamped orbit)
open Packet (Has evolve)
open CTS (initial halted)

def load (w : Word) := (Queue.code repeatOne).row w
def off (x : Row) := ∃ w, true ∈ w ∧ x=load w

def a : Word := [true,false,false,false]
def b : Word := a++[false]
def c : Word := a++[true]

theorem split43 : Split off (-43) := by
  refine ⟨load c,load b,⟨c,by decide,rfl⟩,⟨b,by decide,rfl⟩,?_⟩
  intro t
  have h : stamp repeatOne c=stamp repeatOne b+2^19 := by
    rw [stamped,stamped];decide +kernel
  rw [load,load,orbit,orbit,Int.add_sub_cancel,h,Nat.add_right_comm]
  exact first _

theorem split44 : Split off (-44) := by
  refine ⟨load b,load a,⟨b,by decide,rfl⟩,⟨a,by decide,rfl⟩,?_⟩
  intro t
  have h : stamp repeatOne b=stamp repeatOne a+2^20 := by
    rw [stamped,stamped];decide +kernel
  rw [load,load,orbit,orbit,Int.add_sub_cancel,h,Nat.add_right_comm]
  exact second _

theorem edge : Center.Edge (load [true]) (-898) := by
  have e : Center.Edge seed 0 := (Queue.panel repeatOne).e.start
  have z := e.after 449
  rw [load,Queue.encoded,Queue.prepared,stamped,show 64*(Queue.body [true]+1)+1=449 by decide]
  constructor
  · rw [Ruler.frame,show (-898:Int)+↑(449:Nat)=0-↑(449:Nat) by decide]
    exact z.1
  intro j hj
  rw [Ruler.frame]
  exact z.2 _ (by omega)

def segment (k : Nat) := evolve (15 <<< 918) k

theorem segment_ok (w : Word) :
    Has (load w) (-918) 894 (segment (stamp repeatOne w)) := by
  let t := stamp repeatOne w
  have h : Has seed (-918) (894+2*t) (15 <<< 918) := by
    intro i _
    rw [Nat.testBit_shiftLeft,show 15=Plan.Packed.ones 4 by decide,
      Plan.Packed.ones_bit,seed_bit]
    rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    omega
  intro i hi
  rw [segment,h.after (m:=894) t (by omega) i hi,load,Queue.encoded,
    Queue.prepared,Ruler.frame,show (-918:Int)+t+i= -918+i+t by omega]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem table (z : Bool) :
    mask z 874 (segment 449) (segment 3521) 10 10=0 := by
  cases z <;> decide +kernel

theorem all (r : Nat → Int) (path : Inside r) (z : Bool) :
    Sees r off z := by
  apply coverage path edge ⟨[true],by decide,rfl⟩ split43 split44 _ z
  intro l u v
  have m := segment_ok [true]
  have n := segment_ok [true,true]
  rw [stamped,show 64*(Queue.body [true]+1)+1=449 by decide] at m
  rw [stamped,show 64*(Queue.body [true,true]+1)+1=3521 by decide] at n
  exact strip (T:=10) (W:=874) (L:=918) path.walk (by omega) (by omega)
    m n ⟨_,by decide,rfl⟩ ⟨_,by decide,rfl⟩ (table v)

theorem noCell (r : Nat → Int) (path : Inside r) (z : Bool) :
    ¬(∀ w, Halts CTS.next halted (initial repeatOne w) ↔
      ∃ t, run (load w) t (r t)=z) := by
  intro f
  obtain ⟨x,⟨w,g,rfl⟩,t,u⟩ := all r path z
  exact Queue.Alarm.nonempty g ((f w).mpr ⟨t,u⟩)

end Rule30.Transit.Drift.Binary
