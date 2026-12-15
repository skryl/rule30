import Rule30.DoubleTapeThreeRoute

/-!
A stationary computation through both bridges and a live physical
subtraction. All three states enter the five-state device without
identification. Its answer selects whether to debit the operand.
The leading digit and borrow then select the returning trit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback Control Routing.Op
open Five (Held Device)
open Five.Written (Operand)
set_option Elab.async false

structure Debit where
  number : Operand
  program : Device
  test : Five.State → Bool
  dispatch : Cards.Decoder
  room : 8*number.k+6*program.cost≤381+12928*number.count

namespace Debit


def tuned (u : Operand) (d : Device) (f : Five.State → Bool) (g : Cards.Decoder) : Debit :=
  let m := max u.count ((8*u.k+6*d.cost-381+12927)/12928)
  ⟨{u with count := m},d,f,g,by
    change 8*u.k+6*d.cost≤381+12928*m
    unfold m
    omega⟩

def pad (p : Debit) := 381+12928*p.number.count-8*p.number.k-6*p.program.cost
def period (p : Debit) := 7153+142208*p.number.count+7*p.program.cost
def gate (p : Debit) := Five.OutPort.drive p.test
def choose (p : Debit) (q : State) := p.test (p.program.action (Cards.label q))
def result (p : Debit) (q : State) := p.number.state (p.choose q)
def next (p : Debit) (q : State) := p.dispatch (p.result q)
def handle (p : Debit) (y : Row) := Five.Guarded.compile (Five.Guarded.delay p.pad)
  (p.number.load (Cards.route p.dispatch y))
def make (p : Debit) (y : Row) := Cards.unpack (Dense.load p.program.tape
  (Dense.load p.gate.tape (Five.OutPort.shield (p.handle y))))
def decided (p : Debit) (x : Row) := Recurrent.frame (Cards.port x 3) p.program.cost
def issued (p : Debit) (x : Row) := Five.Written.Pass.issued (p.decided x)
def launch (p : Debit) (x : Row) := Five.Guarded.after (p.issued x) p.pad (2*p.pad)
def written (p : Debit) (x : Row) := p.number.register (p.launch x)

theorem costs (p : Debit) :
    39+13*p.program.cost+132+p.pad+p.number.debit.ticks+39+573=p.period ∧
    59+19*p.program.cost+190+2*p.pad+p.number.debit.cells+57+633=p.period := by
  unfold pad period Five.Rearm.Command.ticks Five.Rearm.duration Five.Rearm.opening Five.Rearm.Command.cells
    Operand.debit
  dsimp only
  have := p.room
  omega

theorem landed (p : Debit) (x : Row) :
    Five.Guarded.after (p.written x) 573 633=run x p.period := by
  have e (u : Operand) (z : Row) :
      u.returnRow z=Five.Guarded.after z u.debit.ticks u.debit.cells := rfl
  rw [written,Operand.register,Cards.recurrent_after,e,launch,issued,
    Five.Written.Pass.issued_at,decided,Cards.recurrent_after,Cards.port.at39]
  simp only [Five.Guarded.after_after,←Nat.add_assoc]
  rw [p.costs.1,p.costs.2,←Cards.run_after]

variable {x y : Row} {p : Debit} {q : State} {n : Nat}

theorem preserve (p : Debit) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have t := Cards.unpack.pins (Dense.pins p.program.safe (Dense.pins p.gate.safe
    (Five.OutPort.shieldPins (Five.Guarded.compile.preserve (Five.Guarded.delay p.pad)
      (Operand.load_pins (u:=p.number) (Cards.route.pins p.dispatch a))))))
  rw [Five.Guarded.delay.cells,show p.gate.tape.length=10 from Device.cost_map _] at t
  rw [←p.costs.2,show 59+19*p.program.cost+190+2*p.pad+p.number.debit.cells+57+633+n=
    57+(19*p.program.tape.length+(19*10+(2*p.pad+(p.number.debit.cells+57+(635+n)))))
    by unfold Device.cost;omega]
  exact t

theorem released (l : Down x (p.make y)) (h : Mode x q) :
    Held (Cards.port x 3)
      (Dense.load p.program.tape (Dense.load p.gate.tape (Five.OutPort.shield (p.handle y))))
      (Cards.label q) ∧
    Held (p.decided x) (Dense.load p.gate.tape (Five.OutPort.shield (p.handle y)))
      (p.program.action (Cards.label q)) ∧
    p.issued x 0=p.choose q ∧ p.launch x 0=p.issued x 0 ∧ p.launch x 1=true ∧
    LeftEq (p.launch x) (p.number.load (Cards.route p.dispatch y)) := by
  have r := Cards.release (y:=Dense.load p.program.tape
    (Dense.load p.gate.tape (Five.OutPort.shield (p.handle y)))) l h
  have a := p.program.run r
  obtain ⟨target,b,g⟩ := Five.OutPort.transmit (f:=p.test) (target:=p.handle y) a
  obtain ⟨_,u,e,v⟩ := Five.Guarded.go (x:=p.issued x) (y:=p.number.load (Cards.route p.dispatch y))
    (Five.Guarded.delay p.pad) target g
  rw [Five.Guarded.delay.ticks,Five.Guarded.delay.cells] at u e v
  rw [Five.Guarded.delay.compute] at e
  exact ⟨r,a,b,e,v,u⟩

structure Trace (p : Debit) (x : Row) (q : State) : Prop where
  trit : Mode x q
  expanded : Rule30.Packet.Has (Cards.port x 3) 0 8 (Five.packet (Cards.label q))
  decision : Rule30.Packet.Has (p.decided x) 0 8 (Five.packet (p.program.action (Cards.label q)))
  command : p.issued x 0=p.choose q
  trigger : p.launch x 0=p.issued x 0
  arithmetic : p.number.Trace (p.launch x)
  packet : Rule30.Packet.Has (p.written x) 0 8 (Five.packet (p.result q))
  output : Mode (run x p.period) (p.next q)

theorem send (l : Down x (p.make y)) (h : Mode x q) :
    p.Trace x q ∧ Down (run x p.period) y ∧ Mode (run x p.period) (p.next q) := by
  obtain ⟨r,a,b,e,g,u⟩ := released l h
  obtain ⟨f,t⟩ := Operand.send (u:=p.number) (x:=p.launch x)
    (y:=Cards.route p.dispatch y) u g
  rw [e,b] at t
  have v := Cards.decode (f:=p.dispatch) t
  rw [show p.number.register (p.launch x)=p.written x by rfl,p.landed] at v
  exact ⟨⟨h,r.data,a.data,b,e,f,t.data,v.2⟩,v⟩

theorem Trace.result (h : p.Trace x q) :
    p.number.digitsOut (p.launch x)=(Five.Written.Packet.top (p.result q)).val ∧
    p.number.returnRow (p.launch x) 0=Five.Written.Packet.wrap (p.result q) := by
  have a := h.arithmetic.quotient
  have b := h.arithmetic.borrow
  rw [h.trigger,h.command] at a b
  exact ⟨a,b⟩

theorem range (p : Debit) (q : State) :
    p.next q=p.dispatch (p.number.state false) ∨
    p.next q=p.dispatch (p.number.state true) := by
  rw [next,result]
  cases p.choose q <;> simp

end Debit
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
