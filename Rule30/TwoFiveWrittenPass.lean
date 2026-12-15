import Rule30.TwoFiveWrittenRegister
import Rule30.DoubleRelayGuardTile

/-!
From one physical packet to the next at the same eight sites.
All five states are admissible at entry. The selected bit controls
a variable-width subtraction and its five-way result returns in
the same packet format. The lower tape works for all five inputs.
-/
namespace Rule30.Two.Feedback.Five.Written
open Control Recurrent Routing.Op
open Rotor.Front (shift)
open Guarded (after)

structure Pass where
  number : Operand
  select : State → Bool
  room : 8*number.k≤461+12928*number.count

namespace Pass

def tuned (u : Operand) (f : State → Bool) : Pass :=
  let m := max u.count ((8*u.k-461+12927)/12928)
  ⟨{u with count := m},f,by change 8*u.k≤461+12928*m;unfold m;omega⟩

def pad (p : Pass) := 461+12928*p.number.count-8*p.number.k
def period (p : Pass) := 6621+142208*p.number.count
def code (p : Pass) := OutPort.drive p.select
def make (p : Pass) (y : Row) := Dense.load p.code.tape
  (OutPort.shield (Guarded.compile (Guarded.delay p.pad) (p.number.load y)))

def next (p : Pass) (s : State) := p.number.state (p.select s)
def issued (x : Row) := Ruler.frame (frame x 10) 2
def launch (p : Pass) (x : Row) := after (issued x) p.pad (2*p.pad)

theorem pos (p : Pass) : 0<p.period := by unfold period;omega

theorem costs (p : Pass) :
    132+p.pad+p.number.debit.ticks+39=p.period ∧
    190+2*p.pad+p.number.debit.cells+57=p.period := by
  unfold pad period Rearm.Command.ticks Rearm.duration Rearm.opening Rearm.Command.cells
    Operand.debit
  dsimp only
  have := p.room
  omega

theorem issued_at (x : Row) : issued x=after x 132 190 := by
  funext i
  change run (fun j => run x 130 (j-60)) 2 (i+2)=run x 132 (i+ -190+132)
  rw [translate,←Rule30.run_add,show i+2-60=i+ -190+132 by omega]

theorem landed (p : Pass) (x : Row) : p.number.register (p.launch x)=run x p.period := by
  have b (z : Row) : frame z 3=after z 39 57 := by
    funext i
    rw [frame,after,shift,Ruler.frame]
    congr 1 <;> omega
  have c (u : Operand) (x : Row) :
      u.returnRow x=after x u.debit.ticks u.debit.cells := rfl
  rw [Operand.register,b,c,launch,issued_at,Guarded.after_after,Guarded.after_after,Guarded.after_after]
  simp only [←Nat.add_assoc,p.costs.1,p.costs.2]
  funext i
  rw [after,shift,Ruler.frame,show i+ -↑p.period+↑p.period=i by omega]

variable {p : Pass} {x y : Row} {n : Nat} {s : State}

theorem preserve (p : Pass) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have t := Dense.pins p.code.safe (OutPort.shieldPins
    (Guarded.compile.preserve (Guarded.delay p.pad) (Operand.load_pins (u:=p.number) a)))
  rw [Guarded.delay.cells,show p.code.tape.length=10 from Device.cost_map _] at t
  rw [←p.costs.2,show 190+2*p.pad+p.number.debit.cells+57+n=
    19*10+(2*p.pad+(p.number.debit.cells+57+n)) by omega]
  exact t

structure Trace (p : Pass) (x : Row) (s : State) : Prop where
  input : Rule30.Packet.Has x 0 8 (Five.packet s)
  command : issued x 0=p.select s
  trigger : p.launch x 0=issued x 0
  written : p.number.Trace (p.launch x)
  output : Rule30.Packet.Has (run x p.period) 0 8 (Five.packet (p.next s))

theorem release (h : Held x (p.make y) s) :
    issued x 0=p.select s ∧ p.launch x 0=issued x 0 ∧
    LeftEq (p.launch x) (p.number.load y) ∧ p.launch x 1=true := by
  obtain ⟨l,b,g⟩ := OutPort.transmit (f:=p.select) (target:=
    Guarded.compile (Guarded.delay p.pad) (p.number.load y)) h
  obtain ⟨_,u,e,r⟩ := Guarded.go (x:=issued x) (y:=p.number.load y) (Guarded.delay p.pad) l g
  rw [Guarded.delay.ticks,Guarded.delay.cells] at u e r
  rw [Guarded.delay.compute] at e
  exact ⟨b,e,u,r⟩

theorem send (h : Held x (p.make y) s) :
    p.Trace x s ∧ Held (run x p.period) y (p.next s) := by
  obtain ⟨b,e,u,r⟩ := release h
  obtain ⟨a,t⟩ := Operand.send (u:=p.number) (x:=p.launch x) (y:=y) u r
  have v : p.launch x 0=p.select s := e.trans b
  rw [v,p.landed] at t
  exact ⟨⟨h.data,b,e,a,t.data⟩,t⟩

theorem Trace.result (h : p.Trace x s) :
    p.number.digitsOut (p.launch x)=(Packet.top (p.next s)).val ∧
      p.number.returnRow (p.launch x) 0=Packet.wrap (p.next s) := by
  have a := h.written.quotient
  have b := h.written.borrow
  rw [h.trigger,h.command] at a b
  exact ⟨a,b⟩

theorem range (p : Pass) (s : State) :
    p.next s=p.number.state false ∨ p.next s=p.number.state true := by
  rw [next]
  cases p.select s <;> simp

end Pass
end Rule30.Two.Feedback.Five.Written
