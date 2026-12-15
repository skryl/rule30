import Rule30.TwoNineSenseBook
import Rule30.TwoNinePortTable
import Rule30.DoubleTapeRemoteBeatShort

/-! Attach an arbitrary Boolean predicate to a finite nine-state computation.
The command tape is common to all nine pairs of input trits. The last
turn deposits a guarded bit at exactly the input to the velocity receiver. -/
namespace Rule30.Two.Feedback.Nine.Alarm
open Recurrent Control Routing.Op Packet
open Rotor.Front
open Rotor.Front.Pair.Compass.DoubleTape
set_option Elab.async false

def turns (d : Device) := 3+d.cost+22
def ticks (d : Device) := 13*turns d
def margin (d : Device) := Remote.index (ticks d)
def date (d : Device) := Remote.date (ticks d) (margin d)
def home (d : Device) : Int := 6*turns d-Remote.site (margin d)
def tip (d : Device) (f : State → Bool) :=
  Dense.load d.tape (Sense.lower (Sense.choose f) Five.Velocity.arm)

def seed (d : Device) (f : State → Bool) (x y : Trit) : Row := fun i =>
  if i<0 then Dense.load Port.loader (tip d f) i
  else if i<13 then (Port.payload x y).testBit i.toNat else false

def start (d : Device) (f : State → Bool) (x y : Trit) :=
  shift (seed d f x y) (-6*↑(turns d))

def input (d : Device) (f : State → Bool) (x y : Trit) :=
  shift (start d f x y) (Remote.site (margin d))

def result (d : Device) (x y : Trit) := d.action (Port.state x y)

theorem loaded (d : Device) (f : State → Bool) (x y : Trit) :
    d.Live (frame (seed d f x y) 3) (Sense.lower (Sense.choose f) Five.Velocity.arm)
      (Port.state x y) := by
  refine Port.enter (fun i l => if_pos l) ?_
  have a := Port.pins (Port.schedule (fun _ => id)) x y
  intro i hi
  rw [a _ hi,Port.input,seed,if_neg (show ¬(0:Int)+↑i<0 by omega),if_neg (show ¬(0:Int)+↑i<0 by omega)]

theorem returned (d : Device) (f : State → Bool) (x y : Trit) :
    Held (frame (seed d f x y) (3+d.cost)) (Sense.lower (Sense.choose f) Five.Velocity.arm)
      (result d x y) := by
  rw [frame_add]
  exact d.run (loaded d f x y)

theorem terminal (d : Device) (f : State → Bool) (x y : Trit) :
    Remote.Terminal (start d f x y) (ticks d) (!f (result d x y)) := by
  have a := Sense.separate (returned d f x y)
  rw [←frame_add,Sense.chosen] at a
  have h : run (start d f x y) (ticks d)=frame (seed d f x y) (turns d) := by
    rw [start,Remote.translated]
    funext j
    rw [frame,shift,ticks]
    congr 1
  exact ⟨by rw [h];exact a.lower,by rw [h];exact a.flag,by rw [h];exact a.high⟩

theorem first (d : Device) (f : State → Bool) (x y : Trit) (t : Nat) :
    Remote.Beat.firstAt (Remote.Beat.six (input d f x y)) t ↔
      t=date d-31 ∧ f (result d x y)=true := by
  rw [input,margin,Remote.Beat.short (terminal d f x y) (Nat.le_refl _),Bool.not_eq_false']
  rfl

theorem spatial (d : Device) (f : State → Bool) (x y : Trit) (t : Nat) :
    Remote.Beat.firstAt (Remote.Beat.snap (input d f x y)) t ↔
      t=date d-40 ∧ f (result d x y)=true := by
  rw [input,margin,Remote.Beat.spatial (terminal d f x y) (Nat.le_refl _),Bool.not_eq_false']
  rfl

theorem temporal (d : Device) (f : State → Bool) (x y : Trit) :
    (∃ t,Remote.Beat.six (input d f x y) t) ↔ f (result d x y)=true := by
  constructor
  · rintro ⟨t,e⟩
    by_cases a : f (result d x y)=true
    · exact a
    exact False.elim (Remote.Beat.earlier (terminal d f x y) (Nat.le_refl _)
      (t:=t) (fun b => absurd (show f (result d x y)=true by simpa using b) a) e)
  exact fun a => ⟨_,((first d f x y _).mpr ⟨rfl,a⟩).1⟩

end Rule30.Two.Feedback.Nine.Alarm
