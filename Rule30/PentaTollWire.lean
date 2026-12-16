import Rule30.PentaTollBinary
import Rule30.PentaTollAction

/-! A generated one-bit command at the end of a slot chooses the
returned status. A new command in any later slot can independently
retain or reverse it. -/
namespace Rule30.Penta.Toll.Wire
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Device Held)
open Rule30.Penta.Splice.Signal (before after loadMap deck)
open Rule30.HiddenTile
open Binary (state)
set_option Elab.async false

abbrev Front := {d : Device // d.cost=770}
def source (b : Bool) := before false (some b)
def status (a : Five.State) := state ((Five.packet a).testBit 5)
def finish (y : Row) := loadMap status y
def splice (y : Row) := deck false (finish y)
def tape (d : Front) (y : Row) := Dense.load d.val.tape (splice y)
def site : Int := -4624
def tick := 10023

def place (d : Front) : Slot where
  load := tape d
  guard := by
    intro x y n g
    have q := Dense.pins d.val.safe (Gate.splicePins false (Gate.protectedMap status g))
    rw [show d.val.tape.length=770 from d.property] at q
    rw [show 14912+n=19*770+(92+(190+n)) by omega]
    exact q

variable {x y : Row} {d : Front} {s : Five.State} {b c : Bool}

theorem offered (h : Held x (tape d y) s) (a : d.val.action s=source b) :
    Splice.Signal.Ready (drift x 10010 (-4620)) false (some b) (finish y) := by
  have u := d.val.run (y:=splice y) h
  rw [a,show d.val.tape.length=770 from d.property,frame] at u
  exact u

theorem trigger (h : Held x (tape d y) s) (a : d.val.action s=source b) :
    run x 10010 (-4613)=b ∧ run x tick site=b ∧ run x 10075 (-4642)=b := by
  have r := offered h a
  have u := Splice.Signal.pulse r
  rw [drift,Fir.view_run,Fir.view,←run_add,Fir.view_run,Fir.view,←run_add] at u
  have l := Splice.record (d:=b) (x:=drift x 10010 (-4620)) (r:=splice y) r
  exact ⟨l,u.1,u.2.1⟩

theorem done (h : Held x (finish y) (after (some c))) :
    Held (drift x 130 (-60)) y (state c) := by
  have g := Splice.Signal.mapRun (f:=status) h
  rw [frame,show status (after (some c))=state c by cases c <;> rfl] at g
  exact g

theorem carries (a : d.val.action s=source b) :
    Carries (place d) s (state b) := by
  intro x y h
  have v := Splice.Signal.delivered (offered (y:=y) h a)
  have q := done (c:=b) v
  have e (z : Row) : Splice.turn z=drift z 65 (-27) := by
    funext j
    rw [Splice.turn,coordinate]
    congr 1;omega
  rw [e,more,more] at q
  exact q

end Rule30.Penta.Toll.Wire
