import Rule30.PentaTollEyeInstall
import Rule30.PentaTollStationMode

/-! Normalize the four independent (phase, eastern input)
pairs to the four ordinary report addresses. No replacement
of a cell or branch-dependent command is involved. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (State Held)
set_option Elab.async false

def state (q b : Bool) : State := Station.Mode.report.addr (q,b)
def launchState (q : Bool) : State := if q then 4 else 0
def middle (q b : Bool) : State :=
  if q then (if b then 1 else 4) else if b then 0 else 3

def entry := [212580,140453,140453]
def clocks := [false,false,false,false]
def endTape (y : Row) := Dense.load entry (Five.load clocks y)
def path (q b : Bool) : Dense.Steps :=
  if q then
    if b then [(22,"31333"),(22,"13333"),(22,"13333")]
    else [(24,"13333"),(23,"13333"),(23,"33133")]
  else if b then [(26,"13333"),(27,"13333"),(28,"13333")]
    else [(24,"13333"),(25,"13333"),(27,"13333")]

theorem safe : entry.all Dense.safe=true := by decide +kernel

theorem tested (q b : Bool) :
    Five.check (middle q b) entry (path q b) 24 (message q b)=true := by
  cases q <;> cases b <;> decide +kernel

theorem rotated (q b : Bool) : Five.eval clocks (middle q b)=state q b := by
  cases q <;> cases b <;> decide +kernel

variable {x y : Row} {q : Bool}

theorem normalize {b : Bool}
    (a : Routing.Op.LeftEq x (endTape y)) (v : Rule30.Packet.Has x 0 24 (message q b)) :
    Held (Recurrent.frame x 15) y (state q b) := by
  have t : Five.Live (Recurrent.frame x 3) clocks y (middle q b) :=
    Five.run_all (x:=x) (y:=Five.load clocks y) (qs:=entry) safe a v (tested q b)
  have r := t.finish
  rw [rotated,←Recurrent.frame_add] at r
  exact r

theorem transport (x : Row) : Recurrent.frame (port x) 15=drift x 58302 5530 := by
  rw [port_actual,frame]
  change drift (drift x 58107 5620) 195 (-90)=_
  rw [more];rfl

theorem Sent.ingress (h : Sent x q (endTape y)) :
    Held (drift x 58302 5530) y (state q (run x 57958 5750)) := by
  obtain ⟨a,v⟩ := h.receive
  rw [←transport,←pick_actual]
  exact normalize (q:=q) (b:=pick (sample x)) a v

end Rule30.Penta.Toll.Eye
