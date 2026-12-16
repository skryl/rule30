import Rule30.PentaTollGate
import Rule30.PentaSpliceSignalRead

/-! Each recurrent slot works directly on the physical packet.
At tick 143 one new bit decides which command is present. -/
namespace Rule30.Penta.Toll.Gate
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Held)
open Rule30.Penta.Splice.Signal (before after tag wire loadMap)
set_option Elab.async false
variable {x y : Row} {a : Five.State} {f : Action} {s : Option Bool} {b d : Bool}

theorem waitFor (h : Held x (tail y) a) : Held (drift x 9880 (-4560)) y a := by
  have q := pad.run h
  rw [padCost,unchanged,frame] at q
  exact q

theorem act (h : Held x (output f y) (after s)) :
    Held (drift x 10010 (-4620)) y (phase (f s)) := by
  have q := Splice.Signal.mapRun (f:=fold f) (y:=tail y) h
  rw [folded,frame] at q
  have v := waitFor q
  rw [more] at v
  exact v

theorem ready (h : Held x (mount f b y) (phase s)) :
    Splice.Signal.Ready (drift x 130 (-60)) b s (output f y) := by
  have q := Splice.Signal.mapRun (f:=arm b) (y:=port f b y) h
  rw [armPhase,frame] at q
  exact q

theorem turn (x : Row) : Splice.turn (drift x 130 (-60))=drift x 195 (-87) := by
  have e (v : Row) : Splice.turn v=drift v 65 (-27) := by
    funext j
    rw [Splice.turn,coordinate]
    congr 1;omega
  rw [e,more]
  congr 1 <;> decide

theorem pulse (h : Held x (mount f b y) (phase s)) :
    Held (drift x 195 (-87)) (output f y) (after (tag s (wire b s))) := by
  have q := Splice.Signal.delivered (ready h)
  rwa [turn] at q

theorem carries (f : Action) (b : Bool) (s : Option Bool) :
    Carries (slot f b) (phase s) (phase (go f b s)) := by
  intro x y h
  have q := act (pulse (f:=f) (b:=b) (s:=s) (y:=y) h)
  rw [more] at q
  exact q

theorem reads (h : Held x (mount f b y) (phase (some d))) :
    x 7=d ∧ run x 1 6=(!d) ∧ run x 130 (-61)=b ∧
      run x 143 (-64)=(b || d) ∧ run x 195 (-82)=(b || d) := by
  have g := Splice.Signal.pulse (ready h)
  rw [drift,HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view,
      HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view] at g
  have a := Splice.Signal.operand (ready h)
  have c := Splice.Bell.Tag.complement (x:=x) (y:=mount f b y) (i:=0) (d:=d)
    (by rw [show Splice.Bell.focus x 0=x by funext j;simp [Splice.Bell.focus]];exact h)
  exact ⟨c.1,c.2,a,g.1,g.2.1⟩

end Rule30.Penta.Toll.Gate
