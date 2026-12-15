import Rule30.DoubleTapePentWatchRead
import Rule30.DoubleTapePentPeriod
import Rule30.TwoFiveLatchRotation

/-! Wrap any five-state transition in three passes. Only the first
pass may report. To handle even a constant-one transition, the
last pass optionally swaps output codes one and two. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback

def back (q : State) : State := q+4
def sample (b : Bool) := table (if b then turn else id)
def unturn (b : Bool) := if b then back else (id : State → State)

theorem restore (b : Bool) (q : State) : unturn b ((sample b).next q)=q := by
  rw [sample,table_next]
  decide +revert +kernel

structure Safe where
  loop : Loop
  length : loop.device.cost=10
  guard : loop.next 0≠1

structure Instruction where
  enabled : Bool
  first : Safe
  last : Safe

def Instruction.action (a : Instruction) (q : State) :=
  a.last.loop.next (a.first.loop.next ((sample a.enabled).next q))

def swap (q : State) : State := if q=1 then 2 else if q=2 then 1 else q
def adjust (v : State) := if v=1 then swap else (id : State → State)

theorem fix (v : State) : adjust v 0≠1 ∧ adjust v v≠1 ∧ ∀ q,adjust v (adjust v q)=q :=
  by decide +revert +kernel

def command (b : Bool) (f : State → State) : Instruction :=
  let g := fun q => f (unturn b q)
  let v := g 0
  ⟨b,⟨table (fun q => adjust v (g q)),cost _,by rw [table_next];exact (fix v).2.1⟩,
    ⟨table (adjust v),cost _,by rw [table_next];exact (fix v).1⟩⟩

theorem command_action (b : Bool) (f : State → State) (q : State) :
    (command b f).action q=f q := by
  simp only [Instruction.action,command,table_next,(fix _).2.2,restore]

def idle := Five.Latch.Once.rest 5

theorem idle_id (q : State) : idle.action q=q := by decide +revert +kernel

def pad (p : Loop) : Loop := ⟨p.device.seq idle⟩

theorem pad_next (p : Loop) (s : State) : (pad p).next s=p.next s := by
  unfold Loop.next pad
  rw [Five.Device.apply_seq,idle_id]

def guarded (b : Bool) (p : Loop) (l : p.device.cost=5) (h : p.next 0≠1) : Instruction :=
  ⟨b,⟨table (unturn b),cost _,by rw [table_next];cases b <;> decide⟩,
    ⟨pad p,by rw [pad,Five.Device.cost_seq,l];rfl,by rwa [pad_next]⟩⟩

theorem guarded_action (b : Bool) (p : Loop) (l : p.device.cost=5) (h : p.next 0≠1)
    (q : State) : (guarded b p l h).action q=p.next q := by
  simp only [Instruction.action,guarded,pad_next,table_next,restore]

def ask (b d : Bool) := guarded b (literal d) rfl
  (by rw [literal_next];cases d <;> decide)

theorem ask_action (b d : Bool) (q : State) :
    (ask b d).action q=(literal d).next q := guarded_action ..

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
