import Rule30.ForwardLoomBraidBell110EastPanel

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

def period : Nat := 10079
def cycle (y : Row) := Bell110.receive.load (outward.load (Holly.Home.Launch (arm y)))
def active (x : Row) := view (run x 1005) (-818)
def face (x : Row) := view (run x 10055) 6
def Round (x : Row) (d : Bool) (y : Row) := LeftEq (view x (-9)) (cycle y) ∧ Hold x d

variable {x y : Row} {d : Bool}

theorem Round.flight (g : Round x d y) :
    Holly.Packet (flying x) (Holly.Home.Launch (arm y)) (enter (lap (pick d))) := by
  obtain ⟨l,t⟩ := Bell110.act (y:=outward.load (Holly.Home.Launch (arm y))) g.1 g.2.1
  have b : view x (-9) 8=d := g.2.2
  have v : Pulse110.step d Phase.low.data=(lap (pick d)).data := by cases d <;> rfl
  rw [b,v] at t
  have p := into (s:=lap (pick d)) (y:=Holly.Home.Launch (arm y)) l t
  have e : view (run (Bell110.finish (view x (-9))) 18) (-10)=flying x := by
    funext i
    rw [Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view,flying,view]
    congr 1 <;> omega
  rwa [e] at p

theorem Round.launch (g : Round x d y) : Launched (active x) d y := by
  have a := Holly.Home.launch g.flight
  have e : Holly.Home.start (flying x)=active x := Cert.launched x
  rw [e] at a
  exact a

theorem arrived (x : Row) : sample (active x)=face x := by
  funext j
  rw [sample,active,view_run,←run_add,view,view,face,view]
  congr 1 <;> omega

theorem Round.front (g : Round x true y) : LeftEq (face x) (tail y) ∧ header (face x) := by
  have a := g.launch.prepared
  rwa [arrived] at a

theorem Round.gate (g : Round x true y) :
    LeftEq (run x 10062) (Bell110.send.load y) ∧
    Has (run x 10062) 0 8 (East.gate (read (face x))) := by
  have z := select (y:=y) g.front.1 g.front.2
  have e : view (run (face x) 7) (-6)=run x 10062 := by
    funext j
    rw [face,view_run,←run_add,view,view]
    congr 1 <;> omega
  dsimp only at z
  rwa [e] at z

theorem Round.next (g : Round x true y) :
    LeftEq (view (run x period) (-9)) y ∧ Hold (run x period) (!(read (face x))) := by
  have z := consume (y:=y) g.gate.1 g.gate.2
  rwa [←run_add] at z

theorem readAt (x : Row) :
    read (face x)=if run x 10055 9 then run x 10055 8 else run x 10055 10 := by rfl

end Rule30.ForwardLoom.Braid.Bell110Dock.East
