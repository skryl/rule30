import Rule30.QueueDialMarksFall

/-! The program counter is external finite control. Each mutable
register holds a gap copied from a previous observation. Testing
for gap one is testing adjacency. The number of the source state
and all the numeric dates below are proof witnesses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Two (Config Instr)

variable {Q : Type}

def marks (c : Config Q) : Config Q := ⟨c.pc,ray c.x,ray c.y⟩

def move (x : Row) (p : Q → Instr Q) (s : Nat) (m : Config Q) (t : Nat) (v : Config Q) :=
  match p m.pc with
  | .incX q => rise x m.x s t v.x ∧ v.pc=q ∧ v.y=m.y
  | .incY q => rise x m.y s t v.y ∧ v.pc=q ∧ v.x=m.x
  | .decX a b => if m.x=1 then t=s+1 ∧ v.pc=b ∧ v.x=m.x ∧ v.y=m.y
      else fall x m.x s t v.x ∧ v.pc=a ∧ v.y=m.y
  | .decY a b => if m.y=1 then t=s+1 ∧ v.pc=b ∧ v.x=m.x ∧ v.y=m.y
      else fall x m.y s t v.y ∧ v.pc=a ∧ v.x=m.x
  | .halt => False

def finish (n : Nat) (p : Q → Instr Q) (s : Nat) (c : Config Q) :=
  match p c.pc with
  | .incX _ => second n s (c.x+1)
  | .incY _ => second n s (c.y+1)
  | .decX _ _ => if c.x=0 then s+1 else second n s c.x
  | .decY _ _ => if c.y=0 then s+1 else second n s c.y
  | .halt => s+1

theorem later (n : Nat) (p : Q → Instr Q) (s : Nat) (c : Config Q) :
    s<finish n p s c := by
  have a (i : Nat) : s<second n s i := by have := cost n s i;omega
  cases h : p c.pc with
  | incX => rw [finish,h];exact a _
  | incY => rw [finish,h];exact a _
  | decX => rw [finish,h];simp only;split
            · omega
            · exact a _
  | decY => rw [finish,h];simp only;split
            · omega
            · exact a _
  | halt => rw [finish,h];exact Nat.lt_succ_self _

theorem step (n : Nat) (j : Int) (p : Q → Instr Q) (s : Nat) (c : Config Q)
    (t : Nat) (v : Config Q) :
    move (field n j) p s (marks c) t v ↔
      ¬Two.stopped p c ∧ t=finish n p s c ∧ v=marks (Two.step p c) := by
  obtain ⟨q,a,b⟩ := c
  obtain ⟨r,y,z⟩ := v
  cases h : p q with
  | incX => simp [move,marks,h,raised,Two.stopped,Two.step,finish,and_assoc,and_left_comm,and_comm]
  | incY => simp [move,marks,h,raised,Two.stopped,Two.step,finish,and_assoc,and_left_comm,and_comm]
  | decX =>
    cases a <;> simp [move,marks,h,lowered,origin,positive,Two.stopped,Two.step,finish,
      and_assoc,and_left_comm,and_comm]
  | decY =>
    cases b <;> simp [move,marks,h,lowered,origin,positive,Two.stopped,Two.step,finish,
      and_assoc,and_left_comm,and_comm]
  | halt => simp [move,marks,h,Two.stopped]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
