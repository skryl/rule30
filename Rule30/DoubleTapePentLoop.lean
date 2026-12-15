import Rule30.DoubleTapePentRelease
import Rule30.DoubleTapePentBridge

/-!
All five packet states survive a stationary pass. A fixed
pair of permutations suffices to describe the two adapters.
No output commands are required beyond the payload.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Two.Feedback Control Routing.Op
open Quad (time cells)
set_option Elab.async false

structure Loop where
  device : Five.Device

namespace Loop

def drift (p : Loop) := 404+6*p.device.cost
def period (p : Loop) := 5836+73*p.device.cost
def make (p : Loop) (y : Row) := unpack (Dense.load p.device.tape (supply p.drift y))
def next (p : Loop) (q : State) := decode (p.device.action (label q))
def after (p : Loop) (x : Row) := Recurrent.frame (port x 41) p.device.cost

theorem lengths (p : Loop) :
    533+13*p.device.cost+(455+time p.drift)=p.period ∧
    781+19*p.device.cost+(611+cells p.drift)=p.period := by
  unfold Quad.time Quad.cells drift period
  omega

variable {p : Loop} {x y : Row} {q : State} {s : Five.State} {n : Nat}

theorem preserve (p : Loop) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  rw [show p.period+n=779+(19*p.device.tape.length+(613+cells p.drift+n)) by
    have e := p.lengths.2;unfold Five.Device.cost at e;omega]
  exact unpack.pins (Dense.pins p.device.safe (supply.pins p.drift a))

theorem released (l : Down x (p.make y)) (h : Mode x q) :
    p.device.Live (port x 41) (supply p.drift y) (label q) :=
  release (y:=Dense.load p.device.tape (supply p.drift y)) l h

theorem absorb (h : Five.Held x (supply p.drift y) s) :
    let z := Five.Guarded.after x (455+time p.drift) (611+cells p.drift)
    Down z y ∧ Mode z (decode s) := by
  apply Pent.send
  rw [encode_decode]
  exact h

structure Trace (p : Loop) (x : Row) (q : State) : Prop where
  phase : Mode x q
  entered : Rule30.Packet.Has (port x 41) 0 8 (Five.packet (label q))
  answer : Rule30.Packet.Has (p.after x) 0 8 (Five.packet (p.device.action (label q)))
  output : Mode (run x p.period) (p.next q)

theorem send (l : Down x (p.make y)) (h : Mode x q) :
    p.Trace x q ∧ Down (run x p.period) y ∧ Mode (run x p.period) (p.next q) := by
  have start := released l h
  have packet := p.device.run start
  have z := absorb (p:=p) packet
  dsimp only at z
  rw [at533,Three.Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    ←Nat.add_assoc 533,←Nat.add_assoc 781,
    show 533+13*p.device.tape.length+(455+time p.drift)=p.period from p.lengths.1,
    show 781+19*p.device.tape.length+(611+cells p.drift)=p.period from p.lengths.2,
    ←Three.Cards.run_after] at z
  exact ⟨⟨h,start.data,packet.data,z.2⟩,z⟩

end Loop
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
