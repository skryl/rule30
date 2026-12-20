import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadReturn

/-!
Cross from a Boolean result to an arbitrary arithmetic program and
back. Interventions below are diagnostic comparisons with the
ordinary autonomous run. Both crossing points carry one mutable bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
set_option maxRecDepth 7100
set_option maxHeartbeats 3300000

structure Task where
  select : Bool → Bool → Bool
  code : Code
  reply : Map

def Task.flag (a : Task) (r : Reg) := a.select r.lo r.hi
def Task.issue (a : Task) : Gate := ⟨fun _=>false,a.select⟩
def Task.output (a : Task) (r : Reg) := final (a.flag r) a.code
def Task.value (a : Task) (r : Reg) := restore a.reply (a.output r)
def Task.span (a : Task) := 101+ticks a.code+cost a.reply
def Task.pairs (a : Task) := 27+3*a.code.length
def Task.returnTime (a : Task) (t : Nat) := t+101+ticks a.code
def Task.returnRay (a : Task) (j : Int) := j+48+6*↑a.code.length
def Task.service (a : Task) (p : Stream) := pass (block a.code (receive a.reply p))
def Task.stream (a : Task) (p : Stream) := drive a.issue (a.service p)

structure Task.Trace (a : Task) (x : Row) (t : Nat) (j : Int) (r : Reg) : Prop where
  start : read x t j=r
  gate : read x (t+84) (j+36)=⟨false,a.flag r⟩
  arithmetic : Loop.Trace x (t+101) (j+48) (a.flag r) a.code
  reply : ray x (a.returnTime t) (a.returnRay j+8)=a.output r
  next : read x (t+a.span) (j+2*↑a.pairs)=a.value r

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {a : Task} {b : Bool}

theorem handled (g : Slot x t j (a.service p) ⟨false,b⟩) :
    Loop.Trace x (t+17) (j+12) b a.code ∧
    Held x (t+17+ticks a.code) (j+12+6*↑a.code.length) (receive a.reply p) (final b a.code) :=
  g.down.program

theorem Slot.task (g : Slot x t j (a.stream p) r) :
    a.Trace x t j r ∧ Slot x (t+a.span) (j+2*↑a.pairs) p (a.value r) := by
  have u : Slot x (t+84) (j+36) (a.service p) ⟨false,a.flag r⟩ := g.gate
  obtain ⟨k,f⟩ := handled u
  rw [show t+84+17=t+101 by omega,show j+36+12=j+48 by omega] at k f
  have w := fromCarrier f
  rw [show t+101+ticks a.code+cost a.reply=t+a.span by unfold Task.span;omega,
    show j+48+6*↑a.code.length+6=j+2*↑a.pairs by unfold Task.pairs;omega] at w
  exact ⟨⟨g.readout,u.readout,k,f.read,w.readout⟩,w⟩

theorem Task.cause (g : Slot x t j (a.stream p) r) (d : Bool) :
    let u := t+84
    let i := j+36+16-↑u
    let y := Guard.trial x u i d
    let z := final d a.code
    let k := j+2*↑a.pairs-↑(t+a.span:Nat)
    Rule30.run x u i=a.flag r ∧ y i=d ∧ (∀m,m≠i → y m=Rule30.run x u m) ∧
    Rule30.run y (17+ticks a.code+cost a.reply) (k+8)=z ∧
    Rule30.run y (17+ticks a.code+cost a.reply) (k+16)=atBit a.reply z := by
  have u : Slot x (t+84) (j+36) (a.service p) ⟨false,a.flag r⟩ := g.gate
  have h := (fromCarrier (handled (u.resume d)).2).raw
  rw [Nat.zero_add,location,location] at h
  refine ⟨u.raw.2,if_pos rfl,fun _ e=>if_neg e,?_⟩
  dsimp only
  have z (i : Int) : j+36+12+6*↑a.code.length+6+i-
      ↑(t+84+(17+ticks a.code+cost a.reply):Nat)=
      j+2*↑a.pairs-↑(t+a.span:Nat)+i := by unfold Task.pairs Task.span;omega
  rw [z 8,z 16] at h
  exact h

theorem Task.reread (g : Slot x t j (a.stream p) r) (d : Bool) :
    let u := a.returnTime t
    let i := a.returnRay j+8-↑u
    let y := Guard.trial x u i d
    Rule30.run x u i=a.output r ∧ y i=d ∧ (∀m,m≠i → y m=Rule30.run x u m) ∧
    Rule30.run y (cost a.reply) (i+6-↑(cost a.reply))=d ∧
    Rule30.run y (cost a.reply) (i+14-↑(cost a.reply))=atBit a.reply d := by
  have u : Slot x (t+84) (j+36) (a.service p) ⟨false,a.flag r⟩ := g.gate
  have k := (handled u).2
  rw [show t+84+17=t+101 by omega,show j+36+12=j+48 by omega] at k
  have h := (fromCarrier (k.resume d)).raw
  rw [Nat.zero_add,location,location] at h
  refine ⟨k.read,if_pos rfl,fun _ e=>if_neg e,?_⟩
  dsimp only [Task.returnTime,Task.returnRay]
  have z (i : Int) : j+48+6*↑a.code.length+6+i-
      ↑(t+101+ticks a.code+cost a.reply:Nat)=
      j+48+6*↑a.code.length+8-↑(t+101+ticks a.code:Nat)+(i-2)-↑(cost a.reply) := by omega
  rw [z 8,z 16] at h
  exact h

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
