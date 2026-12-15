import Rule30.DoubleTapePentRadixIntake

/-!
One fixed division command followed by a live operand command.
A one-site edit at either the remote source or the later west input
changes the final phase. The same construction can then start again.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
open Two.Feedback Routing.Op
set_option Elab.async false

def source : Pass := ⟨0,true,true⟩
def load (k : Nat) (y : Row) := source.make (supply k y)
def time (k : Nat) := 6684+period k
def contact (k : Nat) := 6684+date k
def output (x : Row) := run x 551 (-259)
def changed (k : Nat) (x : Row) := edit k (run x 6684)
def Open (k : Nat) (x y : Row) (b : Bool) :=
  Down x (load k y) ∧ Mode x (phase b)
def Arrived (x y : Row) (b : Bool) := Down x y ∧ Mode x (phase b)

variable {k n : Nat} {b : Bool} {x y : Row}

theorem costs (k : Nat) : time k=9732+11*k ∧ contact k=6693+k := by
  unfold time period contact date;omega

theorem load.pins (k : Nat) (h : Pins x n y) : Pins (load k x) (time k+n) (load k y) := by
  have a := source.preserve (supply.pins k h)
  rw [show source.period=6684 by rfl,←Nat.add_assoc] at a
  exact a

theorem Open.producer (h : Open k x y b) :
    source.Installed x (supply k y) (b,false) := by
  exact ⟨h.1,(show phase b=mode (b,false) by cases b <;> rfl) ▸ h.2⟩

theorem Open.produced (h : Open k x y b) :
    source.incoming x=true ∧ output x=(!b) := by
  refine ⟨h.producer.input,?_⟩
  change source.written x=_
  rw [h.producer.output];cases b <;> rfl

theorem Open.intake (h : Open k x y b) :
    Ready k (run x 6684) y (output x) := by
  have a := h.producer.send
  refine ⟨a.1,?_⟩
  have c := Rewrite.signal a.2
  rw [show Rewrite.active (mode (source.dest (b,false)))=(!b) by cases b <;> rfl] at c
  rw [h.produced.2];exact c

theorem Open.altered (h : Open k x y b) :
    Ready k (run (source.edit x) 6133) y (!output x) := by
  have a := h.producer.returned
  refine ⟨a.1,?_⟩
  have c := Rewrite.signal a.2
  rw [show Rewrite.active (mode (source.flip.dest (b,false)))=b by cases b <;> rfl] at c
  rw [h.produced.2,Bool.not_not];exact c

theorem Open.arrive (h : Open k x y b) : Arrived (run x (time k)) y (output x) := by
  rw [time,run_add];exact h.intake.send

/-- The remote output is in the west input slot using the
complement convention of Pass.incoming, with a common east phase.
One tick later it is read back in positive polarity. -/
theorem Open.feedback (h : Open k x y b) :
    let z := run x (contact k)
    z (site k)=(!output x) ∧ z (site k+1)=false ∧
    z (site k+2)=true ∧ z (site k+3)=true ∧
    run z 1 (site k+1)=output x ∧
    run x (time k) (-2)=output x := by
  obtain ⟨u,v,w,r⟩ := h.intake.live.raw
  rw [contact,run_add]
  exact ⟨u,v,w,r,h.intake.live.read,(signal h.arrive.2).1⟩

theorem Open.rearm (h : Open k x (load n y) b) : Open n (run x (time k)) y (!b) := by
  have e := h.arrive
  rwa [h.produced.2] at e

theorem change_source (x : Row) (j : Int) :
    source.edit x j≠run x 551 j ↔ j= -259 := source.single x j

theorem change_slot (k : Nat) (x : Row) (j : Int) :
    changed k x j≠run x (contact k) j ↔ j=site k := by
  rw [contact,run_add];exact one k _ _

theorem Open.source_flip (h : Open k x y b) :
    let z := run (source.edit x) (6133+date k)
    run z 1 (site k+1)=(!output x) ∧
    Arrived (run (source.edit x) (6133+period k)) y (!output x) := by
  rw [run_add,run_add (source.edit x) 6133 (period k)]
  exact ⟨h.altered.live.read,h.altered.send⟩

theorem Open.slot_flip (h : Open k x y b) :
    run (changed k x) 1 (site k+1)=(!output x) ∧
    Arrived (run (changed k x) (remaining k)) y (!output x) :=
  ⟨h.intake.switched.read,h.intake.switched.send⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
