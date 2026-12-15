import Rule30.DoubleTapeThreeReturn
import Rule30.TwoFiveWrittenPass

/-!
Adapters between a trit and a five-state operation, with exact
displacement and exact saved suffix lengths. Any of the five packet
outcomes can be assigned to any trit independently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
open Two.Feedback Control Routing.Op
open Five (Held Device)
open Five.Guarded (after_after)
set_option Elab.async false

abbrev Decoder := Five.State → State
def unlabel (s : Five.State) : State := if s=0 then 0 else if s=4 then 1 else 2
def device (f : Decoder) := Device.map (fun s => label (f s))
def route (f : Decoder) (y : Row) := Dense.load (device f).tape (supply y)

theorem unlabel_label (q : State) : unlabel (label q)=q := by decide +revert +kernel

variable {x y : Row} {q : State} {s : Five.State} {n : Nat} {f : Decoder}

theorem unpack.pins (e : Pins x n y) : Pins (unpack x) (57+n) (unpack y) :=
  Dense.pins exit_safe e

theorem route.pins (f : Decoder) (e : Pins x n y) :
    Pins (route f x) (635+n) (route f y) := by
  have a := Dense.pins (device f).safe (supply.pins e)
  rw [show (device f).tape.length=10 from Device.cost_map _] at a
  rwa [show 635+n=19*10+(445+n) by omega]

theorem recurrent_after (x : Row) (n : Nat) :
    Recurrent.frame x n=Five.Guarded.after x (13*n) (19*n) := by
  funext j
  rw [Recurrent.frame,Five.Guarded.after,shift,Ruler.frame]
  congr 1 <;> omega

theorem run_after (x : Row) (n : Nat) : run x n=Five.Guarded.after x n n := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,show j+ -↑n+↑n=j by omega]

theorem decode (h : Held x (route f y) s) :
    Down (Five.Guarded.after x 573 633) y ∧ Mode (Five.Guarded.after x 573 633) (f s) := by
  have a := (device f).run h
  change Held (Recurrent.frame x (device f).cost) (supply y) ((device f).action s) at a
  rw [device,Device.cost_map,Device.apply_map] at a
  have b := send (q:=f s) a
  rw [run_after,recurrent_after,after_after] at b
  exact b

/-- Emit a trit, run a 5-state device and absorb its decoded packet. -/
theorem circuit (d : Device) (l : Down x (unpack (Dense.load d.tape (route f y))))
    (h : Mode x q) :
    let z := Five.Guarded.after x (612+13*d.cost) (692+19*d.cost)
    Down z y ∧ Mode z (f (d.action (label q))) := by
  have a := d.run (release l h)
  have t := decode (f:=f) a
  rw [port.at39,recurrent_after,after_after,after_after,
    show 39+(13*d.tape.length+573)=612+13*d.cost by unfold Device.cost;omega,
    show 59+(19*d.tape.length+633)=692+19*d.cost by unfold Device.cost;omega] at t
  exact t

theorem identity (l : Down x (unpack (supply y))) (h : Mode x q) :
    Down (Five.Guarded.after x 482 502) y ∧ Mode (Five.Guarded.after x 482 502) q := by
  have a := send (release l h)
  rw [port.at39,run_after,after_after] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
