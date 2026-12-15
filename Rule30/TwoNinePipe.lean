import Rule30.TwoNineReceive
import Rule30.TwoNineSenseBook
import Rule30.DoubleTapeRemoteBeatShort

/-! A nine-state packet may stop moving during a bank operation.
Ordinary turns and stationary delays add separately. Composition
preserves the entire lower continuation and the packet interface. -/
namespace Rule30.Two.Feedback.Nine
open Recurrent Control Routing.Op
open Rotor.Front
open Rotor.Front.Pair.Compass.DoubleTape
set_option Elab.async false

def after (x : Row) (n t : Nat) := shift (run x (13*n+t)) (-6*↑n)

theorem after_add (x : Row) (n t m u : Nat) :
    after x (n+m) (t+u)=after (after x n t) m u := by
  unfold after
  rw [Remote.translated,←run_add,show 13*(n+m)+(t+u)=13*n+t+(13*m+u) by omega]
  funext i
  rw [shift,shift,shift];congr 1;omega

theorem after_frame (x : Row) (n : Nat) : after x n 0=frame x n := by
  funext i
  rw [after,shift,frame,Nat.add_zero];congr 1

theorem after_wait (x : Row) (t : Nat) : after x 0 t=run x t := by
  funext i
  simp [after,shift]

structure Pipe where
  turns : Nat
  delay : Nat
  make : Row → Row
  next : State → State
  send : ∀ {x y : Row} {s : State}, Held x (make y) s →
    Held (after x turns delay) y (next s)

namespace Pipe

def ticks (p : Pipe) := 13*p.turns+p.delay
def output (p : Pipe) (x : Row) := after x p.turns p.delay

def fromDevice (d : Device) : Pipe where
  turns := d.cost
  delay := 0
  make := Dense.load d.tape
  next := d.action
  send := by intro x y s h;rw [after_frame];exact d.run h

def seq (p q : Pipe) : Pipe where
  turns := p.turns+q.turns
  delay := p.delay+q.delay
  make y := p.make (q.make y)
  next s := q.next (p.next s)
  send := by intro x y s h;rw [after_add];exact q.send (p.send h)

def skip : Pipe := fromDevice Device.skip

def chain : List Pipe → Pipe
  | [] => skip
  | p::ps => p.seq (chain ps)

theorem ticks_seq (p q : Pipe) : (p.seq q).ticks=p.ticks+q.ticks := by
  simp only [ticks,seq];omega

theorem out_seq (p q : Pipe) (x : Row) : (p.seq q).output x=q.output (p.output x) :=
  after_add _ _ _ _ _

theorem append (ps us : List Pipe) :
    chain (ps++us)=(chain ps).seq (chain us) := by
  induction ps with
  | nil =>
    simp [chain,seq,skip,fromDevice,Device.cost,Device.skip,Dense.load]
  | cons p ps ih =>
    rw [List.cons_append,chain,ih,chain]
    simp [seq,Nat.add_assoc]

theorem evaluated (ps : List Pipe) (s : State) :
    (chain ps).next s=ps.foldl (fun q p => p.next q) s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem cut {x y : Row} {s : State} {ps us : List Pipe}
    (a : Held x ((chain (ps++us)).make y) s) :
    Held ((chain ps).output x) ((chain us).make y) ((chain ps).next s) := by
  rw [append] at a
  exact (chain ps).send a

end Pipe
end Rule30.Two.Feedback.Nine
