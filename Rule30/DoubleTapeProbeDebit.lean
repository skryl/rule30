import Rule30.DoubleTapeProbeRelay
import Rule30.DoubleTapeThreeEdit

/-! A fresh sample controls a physical subtraction on X. The
written borrow at site 78 controls another subtraction on Y.
The second written borrow supplies the next reset bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Two.Feedback Routing.Op Five.Written
set_option Elab.async false
set_option maxRecDepth 5000

def closed (q : Bool) : State := if q then 0 else 1
def encode (last q : Bool) := if last then closed q else state q

structure Register where
  k : Nat
  value : Nat
  room : value<4^(k+1)
  deriving Repr, DecidableEq

namespace Register

def ofNat (v : Nat) : Register := ⟨Five.Joint.width v,v,Five.Joint.width_ok v⟩
def test (s : Five.State) := decide (s=4)
def decode (last : Bool) (s : Five.State) := encode last (Packet.wrap s)
def cmd (r : Register) (last : Bool) :=
  Debit.tuned ⟨0,r.k,r.value,0,r.room⟩ Five.Device.skip test (decode last)
def size (r : Register) := 4^(r.k+3)
def period (r : Register) := (r.cmd false).period
def borrow (r : Register) (q : Bool) := q && decide (r.value=0)
def mark (r : Register) (x : Row) := run x (r.period-612) 78
def out (r : Register) (z : Bool) (x : Row) :=
  Five.Stationary.value (r.cmd z).number.debit ((r.cmd z).launch x)

theorem duration (r : Register) (z : Bool) :
    (r.cmd z).period=7153+142208*((8*r.k-381+12927)/12928) := by
  change 7153+142208*max 0 ((8*r.k+6*0-381+12927)/12928)+7*0=_
  simp

theorem choose (r : Register) (z q : Bool) : (r.cmd z).choose (state q)=(!q) := by
  change test (Cards.label (state q))=_
  cases q <;> decide

theorem next (r : Register) (z q : Bool) :
    (r.cmd z).next (state q)=encode z (r.borrow q) := by
  change decode z (Packet.result 0 (!(r.cmd z).choose (state q) && decide (r.value=0)))=_
  rw [choose,Bool.not_not]
  change decode z (Packet.result 0 (r.borrow q))=_
  cases r.borrow q <;> rfl

structure Written (r : Register) (z : Bool) (x : Row) (q : Bool) : Prop where
  trace : (r.cmd z).Trace x (state q)
  launch : (r.cmd z).launch x 0=(!q)
  flag : r.mark x=r.borrow q
  balance : r.out z x+q.toNat=r.value+r.size*(r.mark x).toNat
  trit : Mode (run x r.period) (encode z (r.mark x))

theorem send {r : Register} {x y : Row} {z q : Bool}
    (l : Down x ((r.cmd z).make y)) (h : Mode x (state q)) :
    Written r z x q ∧ Down (run x r.period) y := by
  obtain ⟨a,b,c⟩ := Debit.send l h
  have e : (r.cmd z).period=r.period := rfl
  have g : (r.cmd z).launch x 0=(!q) := a.trigger.trans (a.command.trans (choose ..))
  have m : (r.cmd z).number.returnRow ((r.cmd z).launch x) 0=r.mark x := by
    rw [Debit.address,shift,Int.zero_add]
    rfl
  have f := a.arithmetic.borrow
  rw [m,g] at f
  change r.mark x=Packet.wrap (Packet.result 0 ((!(!q)) && decide (r.value=0))) at f
  rw [Bool.not_not] at f
  have wrap (v : Bool) : Packet.wrap (Packet.result 0 v)=v := by cases v <;> decide
  rw [wrap] at f
  change r.mark x=r.borrow q at f
  rw [e,next,←f] at c
  refine ⟨⟨a,g,f,?_,c⟩,b⟩
  have t := Five.Stationary.write a.arithmetic.arithmetic
  change r.out z x+(!((r.cmd z).launch x 0)).toNat=(r.cmd z).number.packed+
    r.size*((r.cmd z).number.returnRow ((r.cmd z).launch x) 0).toNat at t
  rw [m,g,Bool.not_not,Operand.packed] at t
  change _=r.value+4^(r.k+2)*0+_ at t
  rwa [Nat.mul_zero,Nat.add_zero] at t

end Register

structure Registers where
  a : Register
  b : Register
  deriving Repr, DecidableEq

namespace Registers

def ofNat (a b : Nat) : Registers := ⟨Register.ofNat a,Register.ofNat b⟩
def period (r : Registers) := r.a.period+r.b.period
def make (r : Registers) (y : Row) := (r.a.cmd false).make ((r.b.cmd true).make y)
def gate (r : Registers) (q : Bool) := r.b.borrow (r.a.borrow q)
def before (r : Registers) := r.a.value+r.a.size*r.b.value
def after (r : Registers) (x : Row) :=
  r.a.out false x+r.a.size*r.b.out true (run x r.a.period)
def flag (r : Registers) (x : Row) := r.b.mark (run x r.a.period)

structure Trace (r : Registers) (x : Row) (q : Bool) : Prop where
  first : r.a.Written false x q
  second : r.b.Written true (run x r.a.period) (r.a.mark x)
  result : r.flag x=r.gate q
  balance : r.after x+q.toNat=r.before+r.a.size*r.b.size*(r.flag x).toNat
  output : Mode (run x r.period) (closed (r.flag x))

variable {r : Registers} {x y : Row} {q : Bool} {n : Nat}

theorem make.pins (r : Registers) (a : Pins x n y) :
    Pins (r.make x) (r.period+n) (r.make y) := by
  rw [period,Nat.add_assoc]
  exact Debit.preserve _ (Debit.preserve _ a)

theorem gate.true_iff (r : Registers) (q : Bool) :
    r.gate q=true ↔ q=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  simp [gate,Register.borrow,and_assoc]

theorem send (l : Down x (r.make y)) (h : Mode x (state q)) :
    Trace r x q ∧ Down (run x r.period) y := by
  obtain ⟨a,k⟩ := Register.send (r:=r.a) (z:=false) (y:=(r.b.cmd true).make y) l h
  obtain ⟨b,f⟩ := Register.send (r:=r.b) (z:=true) k a.trit
  rw [period,run_add]
  refine ⟨⟨a,b,?_,?_,?_⟩,f⟩
  · rw [flag,b.flag,a.flag];rfl
  · have t := congrArg (fun z => r.a.size*z) b.balance
    simp only [Nat.mul_add,←Nat.mul_assoc] at t
    unfold after before flag
    have := a.balance
    omega
  rw [period,run_add]
  exact b.trit

theorem Trace.launch (h : Trace r x q) :
    (r.b.cmd true).launch (run x r.a.period) 0=(!run x (r.a.period-612) 78) :=
  h.second.launch

end Registers

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
