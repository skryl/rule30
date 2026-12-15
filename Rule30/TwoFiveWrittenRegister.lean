import Rule30.TwoFiveWrittenNumber

/-! The arithmetic packet in one Rule 30 orbit. A raw trigger
acts through the full width and the same fixed 39-tick reader
hands its result to an arbitrary five-state continuation. -/
namespace Rule30.Two.Feedback.Five.Written.Operand
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction.Cascade (Train last)
open Routing.Op (LeftEq Pins)
open Ruler (frame)
open Control

def start (u : Operand) (x : Row) := Rearm.inlet (Rearm.align x u.debit) u.count
def returnRow (u : Operand) (x : Row) := u.debit.tile.exit x
def load (u : Operand) (y : Row) := Rearm.tile u.debit (Packet.load y)
def register (u : Operand) (x : Row) := Recurrent.frame (u.returnRow x) 3
def digitsOut (u : Operand) (x : Row) := Stationary.value u.debit x / 4^(u.k+2)

variable {u : Operand} {x y : Row}

theorem load_pins {n : Nat} (p : Pins x n y) :
    Pins (u.load x) (u.debit.cells+57+n) (u.load y) := by
  rw [Nat.add_assoc]
  exact Rearm.tile.preserve u.debit (Dense.pins Packet.safe p)

theorem activated (h : Rearm.Loaded (Rearm.align x u.debit) u.debit) :
    frame (u.start x) 5930 166=(!x 0 && decide (u.lo%4=0)) := by
  let a := Rearm.align x u.debit
  let z := Rearm.twin a u.debit.count u.debit.k
  have eq : frame (u.start x) 5930 166=frame z 5930 166 := by
    rw [show 5930=5922+8 by decide,Ruler.add,Ruler.add z]
    apply light_cone
    exact fun j _ top => h.1.twinEnd u.debit.k _ (by omega)
  obtain ⟨_,_,hit,_,_,carry,_,_⟩ := Transfer.Active.foreground h.live (Nat.zero_le _)
  rw [Nat.mul_zero,Ruler.origin] at hit carry
  rw [eq]
  refine carry.trans ?_
  rw [hit,show Rearm.align x u.debit (Rearm.pin u.debit.count)=x 0 by
    rw [Rearm.align,shift,show Rearm.pin u.debit.count+ -Rearm.pin u.debit.count=0 by omega]]
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq,u.low]
  cases x 0 <;> simp

theorem carry_site (h : Rearm.Loaded (Rearm.align x u.debit) u.debit) :
    let z := frame (frame (u.start x) 5930) (8*u.k)
    let j := (166:Int)-16*u.k
    Train z j [0,u.hi] ∧ z j=u.carry (x 0) := by
  have t := Written.train h
  rw [u.shape] at t
  obtain ⟨p,b⟩ := t.tail (k:=u.k) (by rw [List.length_append,u.rest_length];omega)
  rw [List.drop_left' u.rest_length] at p
  rw [List.take_left' u.rest_length,u.rest_value] at b
  refine ⟨p,b.trans ?_⟩
  change (frame (u.start x) 5930 166 && decide (u.lo/4=0))=_
  rw [activated h,carry,Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [and_assoc,show u.lo%4=0 ∧ u.lo/4=0 ↔ u.lo=0 by omega]

theorem raw_packet (h : Rearm.Loaded (Rearm.align x u.debit) u.debit) :
    Rule30.Packet.Has (u.returnRow x) 0 9 (Packet.bits u.hi (u.carry (x 0))) := by
  let z := frame (frame (u.start x) 5930) (8*u.k)
  let j := (166:Int)-16*u.k
  obtain ⟨tr,e⟩ := carry_site h
  have p := Packet.pair tr
  rw [e] at p
  have out (i : Int) : u.returnRow x i=frame z 16 (j-32+i) := by
    change shift (frame x u.debit.ticks) (-(u.debit.cells:Int)) i=_
    rw [←Rearm.shift_next,Rearm.next,shift,Rearm.Command.ticks,Rearm.duration,
      Ruler.add,Ruler.add _ 5930,show 8*u.debit.k=8*u.k+16 by change 8*(u.k+2)=_;omega,
      Ruler.add _ (8*u.k)]
    change frame z 16 (i+((166:Int)-16*↑(u.k+2:Nat)))=_
    congr 1
    unfold j
    omega
  intro i hi
  rw [out,Int.zero_add]
  exact p i hi

structure Trace (u : Operand) (x : Row) : Prop where
  arithmetic : Rearm.Step (Rearm.align x u.debit) u.debit
  leading : Rule30.Packet.Has (u.returnRow x) 0 9 (Packet.bits u.hi (u.carry (x 0)))
  borrow : u.returnRow x 0=Packet.wrap (u.state (x 0))
  quotient : u.digitsOut x=(Packet.top (u.state (x 0))).val
  packet : Rule30.Packet.Has (u.register x) 0 8 (Five.packet (u.state (x 0)))

theorem send (h : LeftEq x (u.load y)) (g : x 1=true) :
    u.Trace x ∧ Held (u.register x) y (u.state (x 0)) := by
  unfold load at h
  have l := Rearm.tile.load (x:=x) (d:=u.debit) (y:=Packet.load y) h g
  obtain ⟨s,a,b,_⟩ := Rearm.tile.send (x:=x) (d:=u.debit) (y:=Packet.load y) h g
  rw [Rearm.shift_next] at a b
  have p := raw_packet l
  have r := Packet.send (x:=u.returnRow x) (y:=y) (d:=u.hi) (q:=u.carry (x 0)) a p
  have e : u.debit.tile.exit x 0=Packet.wrap (u.state (x 0)) := b.trans (u.flag _).symm
  refine ⟨⟨s,p,e,?_,r.data⟩,r⟩
  have v := Stationary.write s
  rw [e] at v
  refine u.divide (x 0) (Stationary.value u.debit x) (4^(u.k+2)) (Nat.lt_of_lt_of_le u.small
    (Nat.pow_le_pow_right (by decide) (by omega))) ?_
  rw [← Nat.pow_succ]
  exact v

theorem execute (d : Device) (h : LeftEq x (u.load (Dense.load d.tape y))) (g : x 1=true) :
    u.Trace x ∧ Held (Recurrent.frame (u.register x) d.cost) y (d.action (u.state (x 0))) := by
  obtain ⟨a,b⟩ := send h g
  exact ⟨a,d.run b⟩

end Rule30.Two.Feedback.Five.Written.Operand
