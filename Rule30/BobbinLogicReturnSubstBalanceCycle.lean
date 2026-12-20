import Rule30.BobbinLogicReturnSubstBalanceWriter
import Rule30.ForwardLoomBobbinDriftResult

/-!
Equal-length decoders read the same balanced word as itself or its
pointwise complement. A finite script repeats the conversion on the
previously decoded data, consuming a layer of spacing per round.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def select (b : Bool) : Digit := if b then 1 else 0
def lane : Bool → Tape
  | false => [0,4,4,0,0,0,0,4,4,4,4,4,4,4,1,0]
  | true  => [1,0,4,4,4,4,4,4,4,4,3,3,2,1,4,0]

def update (b : Bool) (w : Word) := w.map fun i => b ^^ i

theorem recover (b i : Bool) :
    Sends (lane b) (binary (tile i)) (lane b) (binary [b ^^ i]) := by
  apply Reel.sound
  cases b <;> cases i <;> decide +kernel

def waiting (b : Bool) (c : Tape) :=
  if c=[] then [] else Drift.convert (lane b) (lane b) c

theorem pause (b : Bool) (c : Tape) :
    Sends (lane b) (waiting b c) (lane b) c := by
  rw [waiting]
  split
  · subst c;exact Sends.empty _
  exact Drift.realizes _ _ _ rfl

theorem decode (b : Bool) (c : Tape) (w : Word) :
    Sends (lane b) (triples (waiting b c) w) (lane b) (row c (update b w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih => exact ((recover b i).join (pause b c)).join ih

theorem bare (b : Bool) (w : Word) :
    Sends (lane b) (binary (layer w)) (lane b) (binary (update b w)) := by
  rw [←triples_nil,←row_nil]
  exact decode b [] w

/-- Each bit is repeated with the same frame. The frame depends on
the remaining script but not on the register size or contents. -/
def frame : Word → Tape
  | [] => []
  | b::s => spacer (waiting b (frame s))

def clock : Word → Tape → Tape
  | [],z => z
  | b::s,z => Drift.command 0 write (Drift.command 0 (lane b) (clock s z))

def load (s : Word) (z : Tape) (w : Word) : State := ⟨0,clock s z ++ row (frame s) w⟩

theorem first (b : Bool) (s : Word) (z : Tape) (w : Word) :
    turns (load (b::s) z w) 22 =
      ⟨0,Drift.command 0 (lane b) (clock s z) ++ triples (waiting b (frame s)) w⟩ := by
  have c := Drift.written 0 write (Drift.command 0 (lane b) (clock s z))
  have h := parallel (waiting b (frame s)) w
  change turns ⟨0,Drift.command 0 write _ ++ row (spacer (waiting b (frame s))) w⟩ write.length=_
  rw [c.run h.1,h.2]
  rfl

theorem step (b : Bool) (s : Word) (z : Tape) (w : Word) :
    turns (load (b::s) z w) 38=load s z (update b w) := by
  have c := Drift.written 0 (lane b) (clock s z)
  have h := decode b (frame s) w
  rw [show 38=22+(lane b).length by cases b <;> rfl,turns.add,first,c.run h.1,h.2,
    show Scale.exit 0 (lane b)=0 by cases b <;> rfl]
  rfl

def evaluate (s w : Word) := s.foldl (fun v b => update b v) w

theorem schedule (u s : Word) (z : Tape) (w : Word) :
    turns (load (u++s) z w) (38*u.length)=load s z (evaluate u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append,List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,step]
    exact ih _

theorem complete (s : Word) (z : Tape) (w : Word) :
    turns (load s z w) (38*s.length)=⟨0,z++binary (evaluate s w)⟩ := by
  have h := schedule s [] z w
  rw [List.append_nil,show load [] z (evaluate s w)=_ from
    (show load [] z (evaluate s w)=State.mk 0 (z++row [] (evaluate s w)) from rfl),
    row_nil] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
