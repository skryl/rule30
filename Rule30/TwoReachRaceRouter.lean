import Rule30.TwoReachRacePort
import Rule30.TwoFiveReceiver

/-!
A guarded bit starts a packet in state 0 or 2. A prescribed device
acts on this live state and its selected predicate becomes a single
physical bit. The complemented result starts the next operation.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Control Feedback.Five
open Routing.Op (LeftEq Pins)
open Recurrent (frame frame_add)
open Packet (Has)

structure Router where
  device : Device
  test : Feedback.Five.State → Bool

namespace Router

def entry (q : Bool) : Feedback.Five.State := if q then 2 else 0
def result (r : Router) (q : Bool) := r.device.action (entry q)
def issue (r : Router) (q : Bool) := r.test (r.result q)
def turns (r : Router) := 8+r.device.cost+10
def ticks (r : Router) := 13*r.turns+3
def cells (r : Router) := 19*r.turns+2
def tape (r : Router) (y : Row) :=
  Dense.load Receiver.codes (Dense.load (Device.ask true).tape
    (Dense.load r.device.tape (Dense.load (OutPort.drive r.test).tape (Port.boundary y))))
def gate (r : Router) (x : Row) := frame x r.turns
def exit (r : Router) (x : Row) (e : Bool) := Port.exit (r.gate x) e

structure Seen (r : Router) (x : Row) : Prop where
  input : Has (frame x 8) 0 8 (packet (entry (x 0)))
  output : Has (frame x (8+r.device.cost)) 0 8 (packet (r.result (x 0)))
  tested : Has (r.gate x) 0 8 (packet (OutPort.encode (r.issue (x 0))))
  wire : r.gate x 2=r.issue (x 0)

variable {x y : Row} {r : Router}

theorem arrive (h : LeftEq x (r.tape y)) :
    r.Seen x ∧ Held (r.gate x) (Port.boundary y) (OutPort.encode (r.issue (x 0))) := by
  let z := Dense.load (OutPort.drive r.test).tape (Port.boundary y)
  let u := Dense.load r.device.tape z
  have a := Receiver.jump (y:=Dense.load (Device.ask true).tape u) h
  have b := (Device.ask true).run a
  rw [← frame_add,show 5+(Device.ask true).tape.length=8 by rfl,
    show (Device.ask true).action (Receiver.result (x 0))=entry (x 0) by cases x 0 <;> rfl] at b
  have c := r.device.run (y:=z) b
  rw [← frame_add] at c
  have f := (OutPort.drive r.test).run (y:=Port.boundary y) c
  rw [← frame_add,OutPort.drive,Device.apply_map,
    show (Device.map _).tape.length=10 from Device.cost_map _] at f
  exact ⟨⟨b.data,c.data,f.data,Port.signal f⟩,f⟩

theorem send (h : LeftEq x (r.tape y)) (e : Bool) :
    r.Seen x ∧ LeftEq (r.exit x e) y ∧
      r.exit x e 0=(!(r.issue (x 0) ^^ e)) ∧ r.exit x e 1=true :=
  ⟨(arrive h).1,Port.transmit (arrive h).2 e⟩

theorem preserve {n : Nat} (r : Router) (a : Pins x n y) :
    Pins (r.tape x) (r.cells+n) (r.tape y) := by
  have h := Dense.pins Receiver.safe (Dense.pins (Device.ask true).safe
    (Dense.pins r.device.safe (Dense.pins (OutPort.drive r.test).safe (Port.preserve a))))
  have g : (OutPort.drive r.test).tape.length=10 := Device.cost_map _
  rw [g,show Receiver.codes.length=5 by rfl,show (Device.ask true).tape.length=3 by rfl,
    show 19*5+(19*3+(19*r.device.tape.length+(19*10+(2+n))))=r.cells+n by
      unfold cells turns Device.cost;omega] at h
  exact h

theorem aligned (r : Router) (x : Row) :
    r.exit x false=Guarded.after x r.ticks r.cells := by
  funext i
  change run (fun j => run x (13*r.turns) (j-6*(r.turns:Int))) 3 (i+ -↑(2:Nat)+↑(3:Nat))=_
  rw [Recurrent.translate,Guarded.after,Rotor.Front.shift,Ruler.frame,ticks,run_add]
  congr 1
  unfold cells
  omega

def tile (r : Router) : Guarded.Tile where
  ticks := r.ticks
  cells := r.cells
  pos := by unfold cells;omega
  act q := !r.issue q
  make := r.tape
  Observed := r.Seen
  preserve := r.preserve
  send := by
    intro x y a _
    have g := send a false
    rw [aligned,Bool.xor_false] at g
    exact g

theorem standalone (r : Router) (x : Row) :
    r.tile.exit x=r.exit x false := (aligned r x).symm

theorem at_site (r : Router) (x : Row) :
    r.gate x 2=run x (13*r.turns) (2-6*(r.turns:Int)) := rfl

end Router
end Rule30.Two.Reach.Race
