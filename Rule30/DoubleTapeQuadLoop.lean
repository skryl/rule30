import Rule30.DoubleTapeQuadRelease
import Rule30.DoubleTapeQuadBridge

/-!
A stationary four-state pass through any five-state packet device.
The eastward return absorbs the exact displacement of the full
circuit without padding. A loop of D turns takes 3330 + 73D ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Two.Feedback Control Routing.Op
open Five (Device)
set_option Elab.async false

abbrev Decoder := Five.State → State

structure Loop where
  device : Device
  decode : Decoder

namespace Loop

def drift (p : Loop) := 195+6*p.device.cost
def period (p : Loop) := 3330+73*p.device.cost

def route (p : Loop) := Device.map (fun s => encode (p.decode s))
def tail (p : Loop) (y : Row) := Dense.load p.route.tape (supply p.drift y)
def make (p : Loop) (y : Row) := unpack (Dense.load p.device.tape (p.tail y))
def next (p : Loop) (q : State) := p.decode (p.device.action (label q))
def after (p : Loop) (x : Row) := Recurrent.frame (port x 15) p.device.cost

theorem lengths (p : Loop) :
    195+13*p.device.cost+(130+(247+time p.drift))=p.period ∧
    287+19*p.device.cost+(190+(290+cells p.drift))=p.period := by
  unfold time cells drift period
  omega

variable {p : Loop} {x y : Row} {q : State} {s : Five.State} {n : Nat}

theorem preserve (p : Loop) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have b := Dense.pins p.route.safe (supply.pins p.drift a)
  rw [show p.route.tape.length=10 from Device.cost_map _] at b
  rw [show p.period+n=285+(19*p.device.tape.length+
      (19*10+(292+cells p.drift+n))) by
    have e := p.lengths.2;unfold Device.cost at e;omega]
  exact unpack.pins (Dense.pins p.device.safe b)

theorem released (l : Down x (p.make y)) (h : Mode x q) :
    p.device.Live (port x 15) (p.tail y) (label q) :=
  release (y:=Dense.load p.device.tape (p.tail y)) l h

theorem absorb (h : Five.Held x (p.tail y) s) :
    let z := Five.Guarded.after x (130+(247+time p.drift)) (190+(290+cells p.drift))
    Down z y ∧ Mode z (p.decode s) := by
  have a := p.route.run h
  change Five.Held (Recurrent.frame x p.route.cost) (supply p.drift y) (p.route.action s) at a
  rw [route,Device.cost_map,Device.apply_map] at a
  have b := Quad.send (q:=p.decode s) a
  dsimp only at b
  rw [Three.Cards.recurrent_after,Five.Guarded.after_after] at b
  exact b

structure Trace (p : Loop) (x : Row) (q : State) : Prop where
  phase : Mode x q
  entered : Rule30.Packet.Has (port x 15) 0 8 (Five.packet (label q))
  answer : Rule30.Packet.Has (p.after x) 0 8 (Five.packet (p.device.action (label q)))
  output : Mode (run x p.period) (p.next q)

theorem send (l : Down x (p.make y)) (h : Mode x q) :
    p.Trace x q ∧ Down (run x p.period) y ∧ Mode (run x p.period) (p.next q) := by
  have start := released l h
  have packet := p.device.run start
  have z := absorb (p:=p) packet
  dsimp only at z
  rw [at195,Three.Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    ←Nat.add_assoc 195,←Nat.add_assoc 287,
    show 195+13*p.device.tape.length+(130+(247+time p.drift))=p.period from p.lengths.1,
    show 287+19*p.device.tape.length+(190+(290+cells p.drift))=p.period from p.lengths.2,
    ←Three.Cards.run_after] at z
  exact ⟨⟨h,start.data,packet.data,z.2⟩,z⟩

end Loop
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
