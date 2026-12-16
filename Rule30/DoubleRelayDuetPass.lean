import Rule30.DoubleRelayDuetReceiver
import Rule30.DoubleRelayDuetLogic

/-!
An ordinary station enters a two-bit arithmetic pass. Both raw
cuts can be overwritten independently. Their receiver uses the
same stationary packet, clock and alarm as the ordinary passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Two.Feedback Control Routing.Op
set_option Elab.async false

structure Pass where
  choose : State → Bits
  dest : Bits → State

namespace Pass
def first (p : Pass) := table (fun q => phase (p.choose q))
def second (p : Pass) := Five.Device.map (fun s => encode (p.dest (decode s)))
def tail (p : Pass) (y : Row) := Dense.load p.second.tape (Pent.supply 566 y)
def after (p : Pass) (y : Row) := receive (p.tail y)
def lower (p : Pass) (y : Row) := carry (p.after y)
def make (p : Pass) (y : Row) :=
  Pent.unpack (Dense.load p.first.device.tape (preload (p.lower y)))
def next (p : Pass) (s : State) := p.dest (update (p.choose s))

variable {p : Pass} {x y : Row} {s : State} {n : Nat}

theorem preserve (p : Pass) (a : Pins x n y) : Pins (p.make x) (7807+n) (p.make y) := by
  have v := Pent.unpack.pins (Dense.pins p.first.device.safe (preloadPins
    (carryPins (receivePins (Dense.pins p.second.safe (Pent.supply.pins 566 a))))))
  have c : p.first.device.tape.length=10 := Five.Device.cost_map _
  have d : p.second.tape.length=10 := Five.Device.cost_map _
  rw [c,d] at v
  intro j lo hi
  exact v j (by unfold Quad.cells;omega) hi

private theorem align (x : Row) (t c : Nat) :
    Five.Guarded.after x t c=shift (run x t) ((t:Int)-c) := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,shift]
  congr 1;omega

theorem opened (l : Down x (p.make y)) (m : Mode x s) :
    Open (run x 673) (p.lower y) ∧ pair (run x 673)=p.choose s := by
  have a : p.first.device.Live (port x 41) (preload (p.lower y)) (label s) :=
    release l m
  have r := p.first.device.run a
  have e : p.first.device.action (label s)=encode (phase (p.choose s)) := by
    rw [first,table,Five.Device.apply_map,unlabel]
  rw [show p.first.device.tape.length=10 from Five.Device.cost_map _,
    at533,Three.Cards.recurrent_after,Five.Guarded.after_after,e,align] at r
  have v := reveal (x:=run x 663) r
  rwa [←run_add] at v

theorem restore (a : Written x (p.after y)) :
    Job.Packet (run x 195) y (p.dest (digits x)) := by
  have u : p.second.Live (shift (run x 65) (-350)) (Pent.supply 566 y)
      (issued (digits x)) := a.send
  have t := p.second.run u
  have e : p.second.action (issued (digits x))=encode (p.dest (digits x)) := by
    rw [second,Five.Device.apply_map,inverse]
  rw [show p.second.tape.length=10 from Five.Device.cost_map _,e] at t
  have eq : Recurrent.frame (shift (run x 65) (-350)) 10=shift (run x 195) (-410) := by
    funext i
    rw [Three.Cards.recurrent_after,align,shift,
      show shift (run x 65) (-350)=(fun j => run x 65 (j-350)) by rfl,
      Recurrent.translate,←run_add,shift]
    apply congrArg (run x 195)
    omega
  rwa [eq] at t

theorem computed (a : Open x (p.lower y)) :
    Job.Packet (run x 211) y (p.dest (update (pair x))) := by
  obtain ⟨t,e⟩ := a.update
  have v := restore (p:=p) t
  rwa [←run_add,e] at v

theorem sent (l : Down x (p.make y)) (m : Mode x s) :
    Job.Packet (run x 884) y (p.next s) := by
  obtain ⟨a,e⟩ := opened l m
  have v := computed a
  rwa [←run_add,e] at v

end Pass
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
